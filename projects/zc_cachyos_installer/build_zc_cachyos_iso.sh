#!/usr/bin/env bash
set -euo pipefail

# ZC Sovereign 0.01% — Custom CachyOS-ZC Bootable Live ISO Builder
# Clones official CachyOS/CachyOS-Live-ISO, injects the ZC Sovereign Calamares
# overlay into `airootfs/`, and builds a flashable `.iso` with `mkarchiso`.
#
# Requirements (on an Arch / CachyOS host):
#   sudo pacman -S archiso git
#
# Usage:
#   sudo bash projects/zc_cachyos_installer/build_zc_cachyos_iso.sh [out_dir]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_DIR="${1:-${PWD}/out_zc_cachyos_iso}"
WORK_DIR="/tmp/zc_cachyos_iso_build"

if [[ "$(id -u)" -ne 0 ]]; then
    echo "ERROR: mkarchiso must be run as root (use sudo)." >&2
    exit 1
fi
command -v mkarchiso >/dev/null 2>&1 || { echo "ERROR: install archiso (pacman -S archiso)" >&2; exit 1; }

rm -rf "${WORK_DIR}"
mkdir -p "${WORK_DIR}" "${OUT_DIR}"

echo "[1/4] Cloning official CachyOS/CachyOS-Live-ISO profile..."
git clone --depth 1 https://github.com/CachyOS/CachyOS-Live-ISO.git "${WORK_DIR}/iso"

PROFILE_DIR="${WORK_DIR}/iso/archiso"
if [[ ! -d "${PROFILE_DIR}" ]]; then
    PROFILE_DIR="${WORK_DIR}/iso"
fi
AIROOTFS="${PROFILE_DIR}/airootfs"

echo "[2/4] Staging ZC Sovereign payload + Calamares module into airootfs..."
bash "${SCRIPT_DIR}/patch_live_calamares.sh" --stage-only --dest "${AIROOTFS}"

cat > "${AIROOTFS}/etc/calamares/modules/shellprocess_zc_sovereign.conf" <<'EOF'
dontChroot: true
timeout: 300
script:
  - "mkdir -p @@ROOT@@/usr/share/zc-sovereign-installer @@ROOT@@/usr/local/bin"
  - "cp -a /usr/share/zc-sovereign-installer/. @@ROOT@@/usr/share/zc-sovereign-installer/"
  - "install -m 0755 /usr/local/bin/zc-cachyos-installer @@ROOT@@/usr/local/bin/zc-cachyos-installer"
  - "chroot @@ROOT@@ /usr/local/bin/zc-cachyos-installer --post-install"
EOF

if [[ -f "${AIROOTFS}/etc/calamares/settings.conf" ]]; then
    python3 "${SCRIPT_DIR}/patch_calamares_settings.py" "${AIROOTFS}/etc/calamares/settings.conf"
else
    # Add systemd/autostart hook so live ISO patches settings.conf once calamares-config is installed
    mkdir -p "${AIROOTFS}/usr/local/bin"
    install -m 0755 "${SCRIPT_DIR}/patch_calamares_settings.py" "${AIROOTFS}/usr/local/bin/zc-patch-calamares-settings"
fi

echo "[3/4] Running mkarchiso..."
mkarchiso -v -w "${WORK_DIR}/work" -o "${OUT_DIR}" "${PROFILE_DIR}"

echo "[4/4] ISO built in: ${OUT_DIR}"
ls -lh "${OUT_DIR}"/*.iso
