# Installeur CachyOS + ZC Sovereign 0,01 % (Overlay Calamares)

Reprend l'**installeur graphique officiel de CachyOS (Calamares)** — tu gardes 100 % des écrans officiels (**disque/partitions/Btrfs/LUKS, choix KDE Plasma / Hyprland / GNOME, `systemd-boot`, pilotes `chwd`, `pacstrap`**) — et installe automatiquement toute la pile **ZC Sovereign 0,01 %** dans ton nouvel OS à la fin de l'installation.

---

## Méthode 1 — Directement depuis la clé USB Live CachyOS officielle (recommandé, 30 secondes)

1. Démarre sur la clé USB **CachyOS Live ISO** officielle.
2. Avant de cliquer sur *Launch Installer*, ouvre un terminal et lance :
   ```bash
   sudo bash projects/zc_cachyos_installer/patch_live_calamares.sh --launch
   ```
3. Dans Calamares :
   - Choisis ton disque / partitions et **systemd-boot** (recommandé pour EAC Linux v2).
   - Sélectionne **KDE Plasma** (ou le bureau de ton choix).
   - Lance l'installation normalement.
4. Au redémarrage sur ton nouveau KDE Plasma :
   - **ZC Gaming Control Center** est déjà dans le menu d'applications KDE Plasma (`/usr/local/bin/zc-gaming --gui`).
   - Le moteur C11 `zc_gaming_loop` (`zc_frame_sync_v1` + `zc_late_reproj_v2` + `scx_zc` eBPF), `zc-clang-cc` v3, le hook Pacman protégé EAC v2 (`/etc/pacman.d/hooks/90-zc-sovereign-upgrade.hook`), `cake` et `THP=madvise` sont déjà configurés.
   - Pour Fortnite, il ne te reste qu'à activer `linux-cachyos-eac` via `eac-setup` de CachyOS (intact et protégé par notre liste d'exclusion).

---

## Méthode 2 — Fabriquer une `.iso` bootable CachyOS-ZC pré-patchée

Sur un PC Arch / CachyOS avec `archiso` :
```bash
sudo pacman -S archiso git
sudo bash projects/zc_cachyos_installer/build_zc_cachyos_iso.sh ./out_iso
```
