# ZC Sovereign 0.01% — Gaming & EAC Linux v2 Kit (`zc-gaming`)

Kit installable en **1 commande** sur CachyOS / Arch Linux pour profiter de l'architecture **1 seul noyau `linux-cachyos-eac` + boucle fermée ZC 0,01 %**, sans jamais toucher à `vmlinuz`, Secure Boot, Proton ou Fortnite.

## Installation (1 commande, sans `sudo`)

```bash
bash projects/zc_gaming_eac/install_zc_gaming.sh
```

Cela compile le moteur C11 `zc_gaming_loop` (`zc_frame_sync_v1.h` + `zc_late_reproj_v2.h` + `zc_ebpf_gen.h`), installe `~/.local/bin/zc-gaming` et ajoute **ZC Gaming Control Center** dans le menu d'applications KDE Plasma.

## Interfaces disponibles

- **Interface graphique (Web Control Center local `127.0.0.1:7742`)** :
  ```bash
  zc-gaming --gui
  ```
- **Tableau de bord TUI interactif (terminal)** :
  ```bash
  zc-gaming
  ```
- **CLI scriptable** :
  ```bash
  zc-gaming doctor --json       # 8 prérequis EAC v2 + eMudhra (fortnite2shell) + sched_ext + ntsync
  zc-gaming bench --json        # Benchmark C11 réel (FrameSync + LateReproj Q16 + eBPF scx_zc)
  zc-gaming launch-env          # Commande Fortnite / Proton / Gamescope / NVIDIA Xid 109
  zc-gaming apply --dry-run     # Prévisualisation du profil sûr (cache shaders 10 Go, CAKE, THP)
  ```
