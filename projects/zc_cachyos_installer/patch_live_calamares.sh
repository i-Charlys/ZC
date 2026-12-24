#!/usr/bin/env bash
set -euo pipefail

# ZC Sovereign 0.01% — CachyOS Live ISO Calamares Patcher
#
# Run this directly inside the official CachyOS Live ISO before launching
# Calamares! You keep 100% of CachyOS's official graphical installer
# (disk partitioning, Btrfs/LUKS, KDE Plasma / Hyprland / GNOME selection,
# systemd-boot, chwd, pacstrap), and Calamares automatically installs the
# ZC Sovereign 0.01% Gaming + Clang Plugin v3 stack into your new OS.
#
# Usage (on CachyOS Live ISO):
#   sudo bash projects/zc_cachyos_installer/patch_live_calamares.sh
#
# Usage (dry-run staging test without modifying host /etc/calamares):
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

echo "[1/3] Staging ZC Sovereign payload into ${STAGE_DIR}..."
mkdir -p "${STAGE_DIR}/projects/zc_gaming_eac" \
         "${STAGE_DIR}/tools/zc_clang_plugin" \
         "${STAGE_DIR}/csrc"

install -m 0755 "${SCRIPT_DIR}/zc_post_install_chroot.sh" "${STAGE_DIR}/zc_post_install_chroot.sh"
install -m 0755 "${ZC_ROOT}/projects/zc_gaming_eac/zc-gaming" "${STAGE_DIR}/projects/zc_gaming_eac/zc-gaming"
install -m 0644 "${ZC_ROOT}/projects/zc_gaming_eac/zc_gaming_loop.c" "${STAGE_DIR}/projects/zc_gaming_eac/zc_gaming_loop.c"

for f in zc_clang_plugin.cpp Makefile zc-clang-cc zc_pacman_upgrade_hook.py 90-zc-sovereign-upgrade.hook; do
    cp -a "${ZC_ROOT}/tools/zc_clang_plugin/${f}" "${STAGE_DIR}/tools/zc_clang_plugin/${f}"
done
chmod 0755 "${STAGE_DIR}/tools/zc_clang_plugin/zc-clang-cc" \
           "${STAGE_DIR}/tools/zc_clang_plugin/zc_pacman_upgrade_hook.py"

for h in zc_frame_sync_v1.h zc_late_reproj_v2.h zc_ebpf_gen.h \
         zc_posix_fastpipe.h zc_posix_fastfork.h zc_posix_fastipc.h \
         zc_posix_fastsync.h zc_posix_fasttmp.h; do
    install -m 0644 "${ZC_ROOT}/csrc/${h}" "${STAGE_DIR}/csrc/${h}"
done

echo "[2/3] Installing Calamares shellprocess_zc_sovereign.conf..."
mkdir -p "${CALAMARES_DIR}/modules"
install -m 0644 "${SCRIPT_DIR}/shellprocess_zc_sovereign.conf" \
                "${CALAMARES_DIR}/modules/shellprocess_zc_sovereign.conf"

if [[ "${STAGE_ONLY}" -eq 1 ]]; then
    echo "[3/3] Stage-only complete (skipped patching ${CALAMARES_DIR}/settings.conf)."
    exit 0
fi

echo "[3/3] Patching ${CALAMARES_DIR}/settings.conf..."
python3 "${SCRIPT_DIR}/patch_calamares_settings.py" "${CALAMARES_DIR}/settings.conf"

# Copy staged payload into Calamares's target copy hook if live ISO copies /etc or runs host script.
# Because `dontChroot: false` executes inside target chroot, we also add a pre-copy helper
# in shellprocess_zc_sovereign.conf? Better: bind/copy from live ISO `/usr/share/zc-sovereign-installer`
# via Calamares's `shellprocess` `@@ROOT@@` variable when dontChroot=true!
cat > "${CALAMARES_DIR}/modules/shellprocess_zc_sovereign.conf" <<'EOF'
# Copies ZC Sovereign payload from Live ISO into target @@ROOT@@ and runs chroot installer.
dontChroot: true
timeout: 300
script:
  - "mkdir -p @@ROOT@@/usr/share/zc-sovereign-installer"
  - "cp -a /usr/share/zc-sovereign-installer/. @@ROOT@@/usr/share/zc-sovereign-installer/"
  - "chroot @@ROOT@@ /usr/share/zc-sovereign-installer/zc_post_install_chroot.sh"
EOF

echo ""
echo "Calamares CachyOS patché avec succès !"
echo "Lance maintenant l'installeur CachyOS normalement, choisis KDE Plasma + ton disque +"
echo "systemd-boot, et ZC Sovereign 0,01% sera installé automatiquement dans ton nouvel OS."

if [[ "${LAUNCH_CALAMARES}" -eq 1 ]]; then
    exec calamares
fi
