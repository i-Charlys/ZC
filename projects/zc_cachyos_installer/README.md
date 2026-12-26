# Installeur CachyOS + ZC Sovereign 0,01 % (écrit en ZC + compatible EAC Linux v2)

Reprend l'**installeur graphique officiel de CachyOS (Calamares)** — tu gardes 100 % des écrans officiels (**disque/partitions/Btrfs/LUKS, KDE Plasma / Hyprland / GNOME, `systemd-boot`, pilotes `chwd`, `pacstrap`**) — piloté par **`zc-cachyos-installer`**, écrit en **ZC canonique (`--strict-syntax`, zéro `malloc`, zéro flottant)** :

- **`zc_cachyos_installer.zc`** + **`zc_installer_os_shim.c`** (frontière POSIX C11 zéro-tas) :
  - `--doctor` : diagnostic 8 points **Easy Anti-Cheat Linux v2** (UEFI, Secure Boot, TPM 2.0, IOMMU, Lockdown, BPF LSM, `kexec`, scan `eMudhra` / `fortnite2shell`).
  - `--patch-calamares <settings.conf> [mods_dir]` : patcheur YAML idempotent préservant l'indentation exacte CachyOS (`0/2` espaces et `2/4` espaces).
  - `--prepare-live [--root <dir>]` : hook boot Live ISO qui patche `calamares-online.sh` juste avant `exec pkexec-wrapper calamares` (car CachyOS réécrit `settings.conf` après `pacman -Sy`) et installe le lanceur bureau.
  - `--post-install [--root <dir>]` : installe `zc-gaming` (GUI KDE Plasma), `zc_gaming_loop`, `scx_zc_biglittle_bpf.c`, `zc-clang-cc`, le hook Pacman avec **denylist EAC v2** (`linux-cachyos-eac`, `easyanticheat`, `proton`, `wine`, `vkd3d`, `dxvk`, `steam`), tous les headers `csrc/*.h` (dont `zc_hetero_mda.h` v2), `THP=madvise` et `cake`.
  - `--selftest` : 5 suites de tests autonomes (YAML 0/2 et 2/4, idempotence, `calamares-online.sh`, `--prepare-live`, `--post-install`).

---

## Compilation (natif + statique x86-64 pour clé USB)

```bash
# Natif (strict syntax, zéro heap)
python3 -m zclang --strict-syntax --opt O3 \
  projects/zc_cachyos_installer/zc_cachyos_installer.zc \
  projects/zc_cachyos_installer/zc_installer_os_shim.c \
  -o zc-cachyos-installer

# Cross-compilation statique x86_64-linux-musl via zig cc
python3 -m zclang --strict-syntax --cc zig --target x86_64-linux-musl --opt O3 \
  projects/zc_cachyos_installer/zc_cachyos_installer.zc \
  projects/zc_cachyos_installer/zc_installer_os_shim.c \
  -o zc-cachyos-installer-x86_64
```

## Utilisation sur clé USB

1. Flashe `cachyos-zc-sovereign-261123-x86_64.iso` sur ta clé USB (**Rufus en mode DD**, **BalenaEtcher**, **Ventoy** ou `dd bs=4M status=progress`).
2. Démarre sur la clé en **UEFI** : le service `zc-sovereign-live-prepare.service` exécute automatiquement `/usr/local/bin/zc-cachyos-installer --prepare-live` et place l'icône **Install CachyOS + ZC Sovereign (EAC v2)** sur le bureau.
3. Dans Calamares : choisis **KDE Plasma** et **`systemd-boot`** (recommandé pour EAC Linux v2).
4. Après le premier redémarrage sur ton nouveau CachyOS : lance `sudo eac-setup` (fourni par CachyOS) pour activer `linux-cachyos-eac` signé, puis ouvre **ZC Gaming Control Center**.
