# Kit Hybride ZC + CachyOS `6.12/cachy` + KDE Plasma 6 (Wayland)

Ce dossier fournit un kit reproductible **honnête et auditable** combinant :
1. Un noyau Linux **CachyOS `6.12/cachy`** compilé avec le wrapper drop-in `bin/zc-kbuild-cc` (mode découverte ou strict CI, télémetrie JSONL `ZC_KBUILD_LOG`, préservation exacte des `.d` pour `fixdep`).
2. Un reçu de vérification **Anneal** (`bin/zc verify --receipt ...`) qui sépare explicitement `proven` (Lean 4.36.0 Core), `assumed` (frontières `#[silicon_op]` / FFI / asm opaque) et `unverified` (unités `.o` en fallback GCC).
3. Un superviseur minimal **`zc_plasma_supervisor.zc`** (ZC canonique `--strict-syntax`, 0 `malloc`, 0 flottant) modélisant la validation `wl_shm` (bornes, stride, overflow) et un ordonnanceur de tuiles borné anti-ABA façon VROOOM.

## Séparation honnête des couches

| Couche | Statut | Technologie réelle |
| :--- | :--- | :--- |
| Théorèmes noyaux (`ZcvidSchedO1Proof.lean`, `ZcvidVirtioVrooomProof.lean`) | **Prouvé Lean 4.36.0 Core** | `Init` uniquement, 0 `sorry`, axiomes $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ |
| Superviseur `zc_plasma_supervisor.zc` | **Compilé ZC $\to$ C11 strict** | `bin/zc --strict-syntax --emit-lib`, testé GCC `-O3 -Werror` + Clang UBSan `-Wpedantic -Werror` |
| Unités Kbuild listées dans `ZC_ALLOWLIST` | **Substitué ou fallback documenté** | Voir `cachyos_hybrid_receipt.json` / `colab_cachyos_dropin_report.json` (`lifted` vs `fallback`) |
| Noyau Linux `CachyOS 6.12/cachy` (reste de l'arbre) | **Compilé par GCC d'origine** | Passthrough transparent via `bin/zc-kbuild-cc` |
| **KDE Plasma 6 / KWin / Qt 6 / Mesa / Wayland** | **Non modifié, isolé en espace utilisateur** | C++17/20 + QML/JS + pilotes GPU amont ; **jamais** réécrit en ZC ni prouvé en Lean 4 |

## Utilisation rapide

```bash
# 1. Test local du superviseur ZC (sans noyau)
./build_cachyos_plasma_hybrid.sh

# 2. Build hybride CachyOS sur un poste Arch/CachyOS réel
LINUX_DIR=/chemin/vers/linux-cachyos-6.12 ./build_cachyos_plasma_hybrid.sh

# 3. Validation Colab CPU-only (aucun GPU/TPU, arrêt garanti dans finally:)
python3 ../zc_linux_turbo/colab_cachyos_dropin.py
```

Le script ne modifie jamais `/boot` automatiquement et ne télécharge aucun binaire depuis Colab.
