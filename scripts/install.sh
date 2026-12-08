#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

ZC_PREFIX="${ZC_PREFIX:-$HOME/.local/share/zc}"
ZC_BIN_DIR="${ZC_BIN_DIR:-$HOME/.local/bin}"
INSTALL_VSCODE=0
RUN_DOCTOR=1

usage() {
    cat <<'EOF'
Usage: scripts/install.sh [OPTIONS]

Install the standalone ZC compiler toolchain (zclang, stdlib, runtime C11 headers/shim).

Options:
  --prefix <dir>    Install prefix (default: $ZC_PREFIX or ~/.local/share/zc)
  --bin-dir <dir>   Directory for the `zc` symlink (default: $ZC_BIN_DIR or ~/.local/bin)
  --vscode          Symlink editors/vscode-zc into ~/.vscode/extensions/zc-lang
  --no-doctor       Skip running `zc doctor` after installation
  -h, --help        Show this help message
EOF
}

while [ "$#" -gt 0 ]; do
    case "$1" in
        --prefix)
            if [ "$#" -lt 2 ]; then
                echo "install.sh: --prefix requires a directory argument" >&2
                exit 1
            fi
            ZC_PREFIX="$2"
            shift 2
            ;;
        --bin-dir)
            if [ "$#" -lt 2 ]; then
                echo "install.sh: --bin-dir requires a directory argument" >&2
                exit 1
            fi
            ZC_BIN_DIR="$2"
            shift 2
            ;;
        --vscode)
            INSTALL_VSCODE=1
            shift
            ;;
        --no-doctor)
            RUN_DOCTOR=0
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "install.sh: unknown option: $1" >&2
            usage >&2
            exit 1
            ;;
    esac
done

if ! command -v python3 >/dev/null 2>&1; then
    echo "install.sh: python3 (>= 3.8) is required to run ZC." >&2
    exit 1
fi

python3 -B "$REPO_ROOT/scripts/package_zc.py" \
    --prefix "$ZC_PREFIX" \
    --bin-dir "$ZC_BIN_DIR"

if [ "$INSTALL_VSCODE" -eq 1 ]; then
    VSCODE_EXT_ROOT="${VSCODE_EXT_DIR:-$HOME/.vscode/extensions}"
    mkdir -p "$VSCODE_EXT_ROOT"
    if [ -d "$ZC_PREFIX/editors/vscode-zc" ]; then
        VSCODE_SRC="$ZC_PREFIX/editors/vscode-zc"
    else
        VSCODE_SRC="$REPO_ROOT/editors/vscode-zc"
    fi
    ln -sfn "$VSCODE_SRC" "$VSCODE_EXT_ROOT/zc-lang"
    echo "Linked VS Code extension: $VSCODE_EXT_ROOT/zc-lang -> $VSCODE_SRC"
fi

case ":${PATH:-}:" in
    *":$ZC_BIN_DIR:"*) ;;
    *)
        echo ""
        echo "Note: $ZC_BIN_DIR is not currently in your PATH."
        echo "Add it to your shell profile:"
        echo "  export PATH=\"$ZC_BIN_DIR:\$PATH\""
        ;;
esac

if [ "$RUN_DOCTOR" -eq 1 ]; then
    echo ""
    "$ZC_BIN_DIR/zc" doctor
fi
