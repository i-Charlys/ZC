#!/usr/bin/env bash
set -euo pipefail

# ZC Sovereign 0.01% — CachyOS Live ISO Calamares Patcher
#
# Uses the native ZC installer (`zc_cachyos_installer.zc` compiled to
# `zc-cachyos-installer`) so 100% of CachyOS's official graphical installer
# (disk partitioning, Btrfs/LUKS, KDE Plasma / Hyprland / GNOME selection,
# systemd-boot, chwd, pacstrap) stays intact and EAC Linux v2 kernels remain untouched.
#
# Usage (on CachyOS Live ISO):
#   sudo bash projects/zc_cachyos_installer/patch_live_calamares.sh [--launch]
#
# Usage (stage-only into a target rootfs / airootfs):
#   bash projects/zc_cachyos_installer/patch_live_calamares.sh --stage-only --dest /tmp/stage

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ZC_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

STAGE_ONLY=0
DEST_ROOT=""
LAUNCH_CALAMARES=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --stage-only) STAGE_ONLY=1; shift ;;
        --dest) DEST_ROOT="${2%/}"; shift 2 ;;
        --launch) LAUNCH_CALAMARES=1; shift ;;
        *) echo "Unknown arg: $1" >&2; exit 1 ;;
    esac
done

STAGE_DIR="${DEST_ROOT}/usr/share/zc-sovereign-installer"
CALAMARES_DIR="${DEST_ROOT}/etc/calamares"
BIN_DIR="${DEST_ROOT}/usr/local/bin"

echo "[1/3] Staging ZC Sovereign payload into ${STAGE_DIR}..."
mkdir -p "${STAGE_DIR}/projects/zc_gaming_eac" \
         "${STAGE_DIR}/projects/zc_cachyos_installer" \
         "${STAGE_DIR}/tools/zc_clang_plugin" \
         "${STAGE_DIR}/csrc" \
         "${BIN_DIR}"

install -m 0644 "${SCRIPT_DIR}/zc_cachyos_installer.zc" "${STAGE_DIR}/projects/zc_cachyos_installer/zc_cachyos_installer.zc"
install -m 0644 "${SCRIPT_DIR}/zc_installer_os_shim.c" "${STAGE_DIR}/projects/zc_cachyos_installer/zc_installer_os_shim.c"
install -m 0755 "${SCRIPT_DIR}/zc_post_install_chroot.sh" "${STAGE_DIR}/zc_post_install_chroot.sh"

install -m 0755 "${ZC_ROOT}/projects/zc_gaming_eac/zc-gaming" "${STAGE_DIR}/projects/zc_gaming_eac/zc-gaming"
install -m 0644 "${ZC_ROOT}/projects/zc_gaming_eac/zc_gaming_loop.c" "${STAGE_DIR}/projects/zc_gaming_eac/zc_gaming_loop.c"
install -m 0644 "${ZC_ROOT}/projects/zc_gaming_eac/scx_zc_biglittle_bpf.c" "${STAGE_DIR}/projects/zc_gaming_eac/scx_zc_biglittle_bpf.c"

for f in zc_clang_plugin.cpp Makefile zc-clang-cc zc_pacman_upgrade_hook.py 90-zc-sovereign-upgrade.hook; do
    cp -a "${ZC_ROOT}/tools/zc_clang_plugin/${f}" "${STAGE_DIR}/tools/zc_clang_plugin/${f}"
done
chmod 0755 "${STAGE_DIR}/tools/zc_clang_plugin/zc-clang-cc" \
           "${STAGE_DIR}/tools/zc_clang_plugin/zc_pacman_upgrade_hook.py"

for h in "${ZC_ROOT}"/csrc/*.h; do
    install -m 0644 "${h}" "${STAGE_DIR}/csrc/$(basename "${h}")"
done

echo "[2/3] Installing Calamares shellprocess_zc_sovereign.conf..."
mkdir -p "${CALAMARES_DIR}/modules"
install -m 0644 "${SCRIPT_DIR}/shellprocess_zc_sovereign.conf" \
                "${CALAMARES_DIR}/modules/shellprocess_zc_sovereign.conf"

if [[ "${STAGE_ONLY}" -eq 1 ]]; then
    echo "[3/3] Stage-only complete."
    exit 0
fi

# Build native zc-cachyos-installer if not already installed
if [[ ! -x "${BIN_DIR}/zc-cachyos-installer" ]]; then
    echo "[3/3] Building native zc-cachyos-installer from ZC source..."
    python3 -m zclang --strict-syntax --opt O3 \
        "${SCRIPT_DIR}/zc_cachyos_installer.zc" \
        "${SCRIPT_DIR}/zc_installer_os_shim.c" \
        -o "${BIN_DIR}/zc-cachyos-installer"
fi

"${BIN_DIR}/zc-cachyos-installer" --doctor || true
"${BIN_DIR}/zc-cachyos-installer" --prepare-live --root "${DEST_ROOT}"

echo ""
echo "Calamares CachyOS patché avec zc-cachyos-installer (écrit en ZC) !"
echo "Choisis KDE Plasma + systemd-boot dans Calamares, puis lance `eac-setup` apres reboot."

if [[ "${LAUNCH_CALAMARES}" -eq 1 ]]; then
    exec calamares
fi