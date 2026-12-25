#!/usr/bin/env bash
set -euo pipefail

# ZC Sovereign 0.01% — Calamares Post-Install Chroot Hook
# Executed automatically by Calamares inside the newly installed CachyOS target
# (or locally with `--root <dir>` for dry-run / CI testing).
#
# Safety guarantees:
#   - NEVER modifies vmlinuz, linux-cachyos-eac, Secure Boot keys, Proton, or Wine.
#   - Never fails the Calamares install if an optional dev header (llvm-dev) is absent.

ROOT_DIR=""
if [[ "${1:-}" == "--root" && -n "${2:-}" ]]; then
    ROOT_DIR="${2%/}"
fi

STAGE_DIR="${ROOT_DIR}/usr/share/zc-sovereign-installer"
BIN_DIR="${ROOT_DIR}/usr/local/bin"
LIB_DIR="${ROOT_DIR}/usr/local/lib/zc_clang_plugin"
APP_DIR="${ROOT_DIR}/usr/share/applications"
HOOK_DIR="${ROOT_DIR}/etc/pacman.d/hooks"
CFG_DIR="${ROOT_DIR}/etc/zc-sovereign"
SYSCTL_DIR="${ROOT_DIR}/etc/sysctl.d"
TMPFILES_DIR="${ROOT_DIR}/etc/tmpfiles.d"
LOG_DIR="${ROOT_DIR}/var/log"

mkdir -p "${BIN_DIR}" "${LIB_DIR}" "${APP_DIR}" "${HOOK_DIR}" "${CFG_DIR}" \
         "${SYSCTL_DIR}" "${TMPFILES_DIR}" "${LOG_DIR}"

echo "[zc-post-install] Installing ZC Sovereign 0.01% stack into '${ROOT_DIR:-/}'..."

# 1. Compile C11 closed-loop engine (zc_gaming_loop)
LOOP_STATUS="skipped_no_cc"
CC_BIN="${CC:-$(command -v clang || command -v gcc || command -v cc || true)}"
if [[ -n "${CC_BIN}" && -f "${STAGE_DIR}/projects/zc_gaming_eac/zc_gaming_loop.c" ]]; then
    if "${CC_BIN}" -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG \
        "${STAGE_DIR}/projects/zc_gaming_eac/zc_gaming_loop.c" \
        -o "${BIN_DIR}/zc_gaming_loop"; then
        if "${BIN_DIR}/zc_gaming_loop" --selftest --frames 64 >/dev/null; then
            LOOP_STATUS="ok"
        else
            LOOP_STATUS="selftest_failed"
        fi
    else
        LOOP_STATUS="compile_failed"
    fi
fi

# 2. Install zc-gaming (CLI + TUI + Web GUI) & KDE Plasma .desktop entry
install -m 0755 "${STAGE_DIR}/projects/zc_gaming_eac/zc-gaming" "${BIN_DIR}/zc-gaming"
cat > "${APP_DIR}/zc-gaming.desktop" <<'EOF'
[Desktop Entry]
Type=Application
Name=ZC Gaming Control Center
Comment=ZC Sovereign 0.01% Gaming & EAC Linux v2 Dashboard
Exec=/usr/local/bin/zc-gaming --gui
Icon=applications-games
Terminal=false
Categories=Game;System;Utility;
EOF

# 3. Install zc-clang-cc, Pacman ALPM hook, and Clang plugin sources
install -m 0755 "${STAGE_DIR}/tools/zc_clang_plugin/zc-clang-cc" "${BIN_DIR}/zc-clang-cc"
install -m 0755 "${STAGE_DIR}/tools/zc_clang_plugin/zc_pacman_upgrade_hook.py" "${BIN_DIR}/zc-pacman-upgrade-hook"
install -m 0644 "${STAGE_DIR}/tools/zc_clang_plugin/90-zc-sovereign-upgrade.hook" "${HOOK_DIR}/90-zc-sovereign-upgrade.hook"
install -m 0644 "${STAGE_DIR}/tools/zc_clang_plugin/zc_clang_plugin.cpp" "${LIB_DIR}/zc_clang_plugin.cpp"
install -m 0644 "${STAGE_DIR}/tools/zc_clang_plugin/Makefile" "${LIB_DIR}/Makefile"

# Copy required csrc headers for zc-clang-cc rewrites
mkdir -p "${ROOT_DIR}/usr/local/include/zc_csrc"
cp -f "${STAGE_DIR}"/csrc/*.h "${ROOT_DIR}/usr/local/include/zc_csrc/"

# Optional: build zc_clang_plugin.so if llvm-config + clang++ are available in target
PLUGIN_STATUS="deferred_no_llvm_dev"
_HAS_LLVM_CFG=0
for _lc in llvm-config llvm-config-21 llvm-config-20 llvm-config-19 llvm-config-18; do
    if command -v "${_lc}" >/dev/null 2>&1; then
        _HAS_LLVM_CFG=1
        break
    fi
done
if [[ "${_HAS_LLVM_CFG}" -eq 1 && -f /usr/include/clang/Frontend/FrontendPluginRegistry.h ]]; then
    if (cd "${LIB_DIR}" && make >/dev/null 2>&1); then
        PLUGIN_STATUS="ok"
    else
        PLUGIN_STATUS="build_deferred"
    fi
fi

# 4. Write safe EAC-protected Pacman targets manifest
cat > "${CFG_DIR}/targets.json" <<'EOF'
{
  "policy": "eac_v2_safe_userland_only",
  "dual_boot_fallback_policy": "keep_stock_cachyos_entry",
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

# 5. Safe lockdown=integrity-compatible runtime defaults (THP madvise + network low-latency)
cat > "${TMPFILES_DIR}/zc-thp.conf" <<'EOF'
w /sys/kernel/mm/transparent_hugepage/enabled - - - - madvise
w /sys/kernel/mm/transparent_hugepage/defrag - - - - defer+madvise
EOF

cat > "${SYSCTL_DIR}/99-zc-gaming.conf" <<'EOF'
# ZC Sovereign 0.01% — Safe lockdown=integrity-compatible gaming defaults
net.core.default_qdisc = cake
vm.max_map_count = 2147483642
EOF

# 6. Write installation receipt
cat > "${LOG_DIR}/zc-sovereign-install.json" <<EOF
{
  "installer": "cachyos-calamares-zc-overlay",
  "zc_gaming_loop": "${LOOP_STATUS}",
  "zc_clang_plugin": "${PLUGIN_STATUS}",
  "eac_v2_policy": "keep_signed_kernel_untouched",
  "desktop_entry": "/usr/share/applications/zc-gaming.desktop"
}
EOF

echo "[zc-post-install] Done: loop=${LOOP_STATUS} plugin=${PLUGIN_STATUS}"
