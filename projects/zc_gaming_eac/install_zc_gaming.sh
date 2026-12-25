#!/usr/bin/env bash
set -euo pipefail

# ZC Sovereign 0.01% Gaming & EAC Linux v2 — 1-Command Installer (CachyOS / Arch)
# Installs `zc-gaming` (TUI + Web GUI + CLI) and compiles `zc_gaming_loop` (C11).
# Default: user-local install in ~/.local/bin (NO sudo, NEVER touches vmlinuz / EAC / Proton).
# Optional: pass --system to install into /usr/local/bin.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PREFIX="${HOME}/.local"
if [[ "${1:-}" == "--system" ]]; then
    PREFIX="/usr/local"
fi

BIN_DIR="${PREFIX}/bin"
APP_DIR="${HOME}/.local/share/applications"
CFG_DIR="${HOME}/.config/zc-gaming"

mkdir -p "${BIN_DIR}" "${APP_DIR}" "${CFG_DIR}"

echo "[1/4] Compiling C11 closed-loop engine (zc_gaming_loop)..."
CC_BIN="${CC:-$(command -v clang || command -v cc || command -v gcc)}"
"${CC_BIN}" -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG \
    "${SCRIPT_DIR}/zc_gaming_loop.c" \
    -o "${BIN_DIR}/zc_gaming_loop"
"${BIN_DIR}/zc_gaming_loop" --selftest --frames 64 >/dev/null
echo "      OK: ${BIN_DIR}/zc_gaming_loop (selftest PASS)"

if command -v clang >/dev/null 2>&1 && [[ -f "${SCRIPT_DIR}/scx_zc_biglittle_bpf.c" ]]; then
    if clang --target=bpf -O2 -Wall -Wextra -Werror -c \
        "${SCRIPT_DIR}/scx_zc_biglittle_bpf.c" \
        -o "${CFG_DIR}/scx_zc_biglittle_bpf.o" 2>/dev/null; then
        echo "      OK: ${CFG_DIR}/scx_zc_biglittle_bpf.o (real ELF64 eBPF bytecode)"
    fi
fi

echo "[2/4] Installing zc-gaming interface (CLI + TUI + Web GUI)..."
install -m 0755 "${SCRIPT_DIR}/zc-gaming" "${BIN_DIR}/zc-gaming"

echo "[3/4] Installing KDE Plasma / Desktop menu launcher..."
cat > "${APP_DIR}/zc-gaming.desktop" <<EOF
[Desktop Entry]
Type=Application
Name=ZC Gaming Control Center
Comment=ZC Sovereign 0.01% Gaming & EAC Linux v2 Dashboard
Exec=${BIN_DIR}/zc-gaming --gui
Icon=applications-games
Terminal=false
Categories=Game;System;Utility;
EOF

echo "[4/4] Writing safe userland-only manifest (${CFG_DIR}/targets_gaming.json)..."
cat > "${CFG_DIR}/targets_gaming.json" <<'EOF'
{
  "policy": "eac_v2_safe_userland_only",
  "excluded_packages": [
    "linux-cachyos-eac",
    "easyanticheat",
    "proton",
    "wine",
    "vkd3d",
    "dxvk",
    "steam"
  ],
  "targets": [],
  "binary_targets": []
}
EOF

echo ""
echo "Installation terminée !"
echo "  - Interface TUI : ${BIN_DIR}/zc-gaming"
echo "  - Interface GUI : ${BIN_DIR}/zc-gaming --gui  (ou via le menu KDE Plasma : 'ZC Gaming Control Center')"
echo "  - Audit EAC v2  : ${BIN_DIR}/zc-gaming doctor"
echo "  - Benchmark C11 : ${BIN_DIR}/zc-gaming bench"
