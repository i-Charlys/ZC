"use strict";

/**
 * Zero-npm-dependency VS Code LSP Client for ZC (`zclang.lsp_server`).
 *
 * Communicates over stdio using exact UTF-8 byte `Content-Length` JSON-RPC 2.0
 * framing and wires live diagnostics, X-Ray inlay hints (AARA/Storage/BCE),
 * hover, go-to-definition, UFCS completion, and canonical formatting directly
 * to VS Code's native language providers.
 */

const vscode = require("vscode");
const cp = require("child_process");
const path = require("path");
const fs = require("fs");

class ZcJsonRpcClient {
  constructor(command, args, cwd, outputChannel, onDiagnostics) {
    this.command = command;
    this.args = args;
    this.cwd = cwd;
    this.output = outputChannel;
    this.onDiagnostics = onDiagnostics;
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.buffer = Buffer.alloc(0);
    this.initialized = false;
  }

  start() {
    this.output.appendLine(`[zc-lsp] spawning: ${this.command} ${this.args.join(" ")} (cwd=${this.cwd})`);
    this.proc = cp.spawn(this.command, this.args, {
      cwd: this.cwd,
      stdio: ["pipe", "pipe", "pipe"],
    });

    this.proc.stdout.on("data", (chunk) => this._onData(chunk));
    this.proc.stderr.on("data", (chunk) => {
      this.output.appendLine(`[zc-lsp stderr] ${chunk.toString("utf8").trimEnd()}`);
    });
    this.proc.on("exit", (code, signal) => {
      this.output.appendLine(`[zc-lsp] exited (code=${code}, signal=${signal})`);
      for (const [, entry] of this.pending) {
        entry.reject(new Error(`zc-lsp exited (code=${code})`));
      }
      this.pending.clear();
      this.proc = null;
      this.initialized = false;
    });
    this.proc.on("error", (err) => {
      this.output.appendLine(`[zc-lsp error] ${err.message}`);
      for (const [, entry] of this.pending) {
        entry.reject(err);
      }
      this.pending.clear();
      this.proc = null;
      this.initialized = false;
    });

    return this.request("initialize", {
      processId: process.pid,
      rootUri: vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders.length > 0
        ? vscode.workspace.workspaceFolders[0].uri.toString()
        : null,
      capabilities: {
        textDocument: {
          inlayHint: { dynamicRegistration: false },
          hover: { contentFormat: ["markdown", "plaintext"] },
          completion: { completionItem: { snippetSupport: false } },
        },
      },
    }).then((res) => {
      this.notify("initialized", {});
      this.initialized = true;
      return res;
    });
  }

  _writeMessage(payload) {
    if (!this.proc || !this.proc.stdin.writable) {
      return;
    }
    const body = Buffer.from(JSON.stringify(payload), "utf8");
    const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii");
    this.proc.stdin.write(Buffer.concat([header, body]));
  }

  request(method, params) {
    return new Promise((resolve, reject) => {
      if (!this.proc) {
        reject(new Error("zc-lsp is not running"));
        return;
      }
      const id = this.nextId++;
      this.pending.set(id, { resolve, reject });
      this._writeMessage({ jsonrpc: "2.0", id, method, params });
    });
  }

  notify(method, params) {
    this._writeMessage({ jsonrpc: "2.0", method, params });
  }

  _onData(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    while (true) {
      const sepIdx = this.buffer.indexOf("\r\n\r\n");
      if (sepIdx === -1) {
        break;
      }
      const headerStr = this.buffer.slice(0, sepIdx).toString("ascii");
      const match = /content-length:\s*(\d+)/i.exec(headerStr);
      if (!match) {
        this.buffer = this.buffer.slice(sepIdx + 4);
        continue;
      }
      const contentLen = parseInt(match[1], 10);
      const bodyStart = sepIdx + 4;
      if (this.buffer.length < bodyStart + contentLen) {
        break;
      }
      const bodyBytes = this.buffer.slice(bodyStart, bodyStart + contentLen);
      this.buffer = this.buffer.slice(bodyStart + contentLen);
      let msg;
      try {
        msg = JSON.parse(bodyBytes.toString("utf8"));
      } catch (err) {
        this.output.appendLine(`[zc-lsp parse error] ${err.message}`);
        continue;
      }
      this._handleMessage(msg);
    }
  }

  _handleMessage(msg) {
    if (typeof msg.id !== "undefined" && this.pending.has(msg.id)) {
      const entry = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) {
        entry.reject(new Error(msg.error.message || "LSP error"));
      } else {
        entry.resolve(msg.result);
      }
      return;
    }
    if (msg.method === "textDocument/publishDiagnostics" && msg.params) {
      this.onDiagnostics(msg.params.uri, msg.params.diagnostics || []);
    }
  }

  async stop() {
    if (!this.proc) {
      return;
    }
    const proc = this.proc;
    try {
      await this.request("shutdown", null);
      this.notify("exit", null);
      if (proc.stdin && proc.stdin.writable) {
        proc.stdin.end();
      }
    } catch (_) {
      // Ignore shutdown errors on exit
    }
    await new Promise((resolve) => {
      if (proc.exitCode !== null || proc.killed) {
        resolve();
        return;
      }
      const timer = setTimeout(() => {
        try {
          proc.kill();
        } catch (_) {
          // Ignore kill errors
        }
        resolve();
      }, 500);
      proc.once("exit", () => {
        clearTimeout(timer);
        resolve();
      });
    });
    this.proc = null;
    this.initialized = false;
  }
}

function lspRangeToVsRange(r) {
  return new vscode.Range(
    new vscode.Position(r.start.line, r.start.character),
    new vscode.Position(r.end.line, r.end.character)
  );
}

function lspSeverityToVs(sev) {
  if (sev === 1) return vscode.DiagnosticSeverity.Error;
  if (sev === 2) return vscode.DiagnosticSeverity.Warning;
  if (sev === 3) return vscode.DiagnosticSeverity.Information;
  return vscode.DiagnosticSeverity.Hint;
}

function resolveServerCommand(context) {
  const cfg = vscode.workspace.getConfiguration("zc");
  const serverPath = (cfg.get("serverPath") || "").trim();
  const pythonPath = (cfg.get("pythonPath") || "python3").trim();
  const workspaceRoot =
    vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders.length > 0
      ? vscode.workspace.workspaceFolders[0].uri.fsPath
      : path.resolve(context.extensionPath, "..", "..");

  if (serverPath) {
    try {
      const stat = fs.statSync(serverPath);
      if (stat.isDirectory()) {
        return { cmd: pythonPath, args: ["-B", "-m", "zclang.lsp_server"], cwd: serverPath };
      }
      return { cmd: serverPath, args: ["lsp"], cwd: workspaceRoot };
    } catch (_) {
      return { cmd: serverPath, args: ["lsp"], cwd: workspaceRoot };
    }
  }

  // Prefer workspace root if it contains `zclang/lsp_server.py`, else repo parent of extension
  const candidateCwd = fs.existsSync(path.join(workspaceRoot, "zclang", "lsp_server.py"))
    ? workspaceRoot
    : path.resolve(context.extensionPath, "..", "..");
  return { cmd: pythonPath, args: ["-B", "-m", "zclang.lsp_server"], cwd: candidateCwd };
}

let client = null;

async function activate(context) {
  const output = vscode.window.createOutputChannel("ZC Language Server");
  const diagnostics = vscode.languages.createDiagnosticCollection("zc");
  const inlayEmitter = new vscode.EventEmitter();

  const onDiagnostics = (uriStr, lspDiags) => {
    const uri = vscode.Uri.parse(uriStr);
    const vsDiags = lspDiags.map((d) => {
      const diag = new vscode.Diagnostic(
        lspRangeToVsRange(d.range),
        d.message,
        lspSeverityToVs(d.severity)
      );
      if (d.code) diag.code = d.code;
      diag.source = d.source || "zc";
      return diag;
    });
    diagnostics.set(uri, vsDiags);
    inlayEmitter.fire();
  };

  const spec = resolveServerCommand(context);
  client = new ZcJsonRpcClient(spec.cmd, spec.args, spec.cwd, output, onDiagnostics);
  try {
    await client.start();
  } catch (err) {
    output.appendLine(`[zc-lsp] failed to start: ${err.message}`);
    vscode.window.showWarningMessage(`ZC Language Server failed to start: ${err.message}`);
    return;
  }

  const syncOpen = (doc) => {
    if (doc.languageId !== "zc" || !client || !client.initialized) return;
    client.notify("textDocument/didOpen", {
      textDocument: {
        uri: doc.uri.toString(),
        languageId: "zc",
        version: doc.version,
        text: doc.getText(),
      },
    });
  };

  vscode.workspace.textDocuments.forEach(syncOpen);

  const selector = { language: "zc" };

  context.subscriptions.push(
    output,
    diagnostics,
    inlayEmitter,
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (e.affectsConfiguration("zc.inlayHints.enable")) {
        inlayEmitter.fire();
      }
    }),
    vscode.workspace.onDidOpenTextDocument(syncOpen),
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId !== "zc" || !client || !client.initialized) return;
      client.notify("textDocument/didChange", {
        textDocument: { uri: e.document.uri.toString(), version: e.document.version },
        contentChanges: [{ text: e.document.getText() }],
      });
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (doc.languageId !== "zc" || !client || !client.initialized) return;
      client.notify("textDocument/didSave", {
        textDocument: { uri: doc.uri.toString() },
        text: doc.getText(),
      });
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId !== "zc" || !client || !client.initialized) return;
      client.notify("textDocument/didClose", {
        textDocument: { uri: doc.uri.toString() },
      });
      diagnostics.delete(doc.uri);
    }),

    // Live X-Ray Inlay Hints (AARA / BCE / Storage)
    vscode.languages.registerInlayHintsProvider(selector, {
      onDidChangeInlayHints: inlayEmitter.event,
      async provideInlayHints(doc, range) {
        const enabled = vscode.workspace.getConfiguration("zc").get("inlayHints.enable", true);
        if (!enabled || !client || !client.initialized) return [];
        try {
          const raw = await client.request("textDocument/inlayHint", {
            textDocument: { uri: doc.uri.toString() },
            range: {
              start: { line: range.start.line, character: range.start.character },
              end: { line: range.end.line, character: range.end.character },
            },
          });
          if (!Array.isArray(raw)) return [];
          return raw.map((h) => {
            const hint = new vscode.InlayHint(
              new vscode.Position(h.position.line, h.position.character),
              h.label,
              h.kind === 2 ? vscode.InlayHintKind.Parameter : vscode.InlayHintKind.Type
            );
            hint.paddingLeft = Boolean(h.paddingLeft);
            if (h.tooltip) hint.tooltip = h.tooltip;
            return hint;
          });
        } catch (_) {
          return [];
        }
      },
    }),

    // Hover (Struct sizeof/layout, fn AARA/BCE, locals)
    vscode.languages.registerHoverProvider(selector, {
      async provideHover(doc, pos) {
        if (!client || !client.initialized) return null;
        try {
          const res = await client.request("textDocument/hover", {
            textDocument: { uri: doc.uri.toString() },
            position: { line: pos.line, character: pos.character },
          });
          if (!res || !res.contents) return null;
          const val = typeof res.contents === "string" ? res.contents : res.contents.value;
          const md = new vscode.MarkdownString(val);
          const range = res.range ? lspRangeToVsRange(res.range) : undefined;
          return new vscode.Hover(md, range);
        } catch (_) {
          return null;
        }
      },
    }),

    // Go-to-Definition
    vscode.languages.registerDefinitionProvider(selector, {
      async provideDefinition(doc, pos) {
        if (!client || !client.initialized) return null;
        try {
          const res = await client.request("textDocument/definition", {
            textDocument: { uri: doc.uri.toString() },
            position: { line: pos.line, character: pos.character },
          });
          if (!res || !res.uri || !res.range) return null;
          return new vscode.Location(vscode.Uri.parse(res.uri), lspRangeToVsRange(res.range));
        } catch (_) {
          return null;
        }
      },
    }),

    // UFCS-Aware Completion
    vscode.languages.registerCompletionItemProvider(
      selector,
      {
        async provideCompletionItems(doc, pos) {
          if (!client || !client.initialized) return [];
          try {
            const res = await client.request("textDocument/completion", {
              textDocument: { uri: doc.uri.toString() },
              position: { line: pos.line, character: pos.character },
            });
            const items = Array.isArray(res) ? res : (res && res.items) || [];
            return items.map((it) => {
              const kind =
                typeof it.kind === "number" && it.kind >= 1 && it.kind <= 25
                  ? it.kind - 1
                  : undefined;
              const ci = new vscode.CompletionItem(it.label, kind);
              if (it.detail) ci.detail = it.detail;
              if (it.documentation) ci.documentation = it.documentation;
              if (it.sortText) ci.sortText = it.sortText;
              return ci;
            });
          } catch (_) {
            return [];
          }
        },
      },
      ".",
      ":"
    ),

    // Canonical Document Formatting (`zc fmt`)
    vscode.languages.registerDocumentFormattingEditProvider(selector, {
      async provideDocumentFormattingEdits(doc) {
        if (!client || !client.initialized) return [];
        try {
          const edits = await client.request("textDocument/formatting", {
            textDocument: { uri: doc.uri.toString() },
            options: { tabSize: 4, insertSpaces: true },
          });
          if (!Array.isArray(edits)) return [];
          return edits.map((e) => new vscode.TextEdit(lspRangeToVsRange(e.range), e.newText));
        } catch (_) {
          return [];
        }
      },
    })
  );
}

async function deactivate() {
  if (client) {
    await client.stop();
    client = null;
  }
}

module.exports = { activate, deactivate };
