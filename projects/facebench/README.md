# ZC face à C, Rust et Go sur un journal de 1 Gio

`./run.sh /tmp/fb` construit tout, génère deux journaux de 1 Gio (le second a
20 octets modifiés en place) et mesure. Les quatre programmes impriment les mêmes
réponses et la même empreinte racine, vérifié par `cmp`.

Machine : VM cloud, Xeon (AVX-512) 4 cœurs, 15 Go. gcc 13.3 `-O3 -march=native`,
rustc 1.100.1 (`target-cpu=native`, LTO), Go 1.27.5 (`GOAMD64=v3`), ZC 4.5.0
(gcc). Fichiers déjà en mémoire sauf mention, 4 fils, médianes (7 passages pour
les parcours, 5 pour les constructions, 101 pour les mises à jour).

## A. Usage ordinaire : chaque question relit le fichier (ms)

| | C | Rust | Go | ZC + hôte C |
|---|---:|---:|---:|---:|
| compter « ERROR » | 18.7 | 18.2 | 87 | 23 |
| compter par code | 136 | 112 | 139 | 217 |
| 10 requêtes les plus lentes | 142 | 124 | 140 | 209 |
| trouver où deux versions diffèrent | 14.8 | 14.5 | 15.4 | 19.6 |

Outils : C = AVX2 écrit à la main + `memchr` + OpenMP ; Rust = `memchr::memmem` +
rayon ; Go = `bytes.Count` + goroutines ; ZC = boucle auto-vectorisée +
`str_find_byte` de sa bibliothèque + `par for`.

À froid (processus entier, caches vidés) : compter = C 405, Rust 406, Go 498,
ZC 413 ms. Le disque virtuel seul (`cat`) prend environ 335 ms.

## B. Le même arbre de réponses partielles dans les quatre

Morceaux de 64 Kio coupés sur les fins de ligne ; chaque nœud garde empreinte,
compte, codes et top 10.

| | C | Rust | Go | ZC + hôte C |
|---|---:|---:|---:|---:|
| construire, 4 fils (ms) | 227 | 301 | 306 | 338 |
| construire, 1 fil (ms) | 891 | 1130 | 1282 | 1303 |
| après 20 octets modifiés (µs) | 42 | 65 | 64 | 72 |
| trouver la différence (µs) | 2.4 | 3.2 | 4.8 | 6.4 |
| arbre en mémoire (Mo) | 83 | 85 | 83 | 83 |
| lignes de la partie arbre | 55 | 103 | 107 | 122 |

Les lignes dépendent beaucoup du style (le C est écrit serré).

Conditions à ne pas oublier : le programme reste en mémoire avec son arbre, on
lui dit où le fichier a changé, et la modification ne déplace pas les octets
(pas d'insertion). Si la seconde version arrive sans qu'on sache ce qui a changé,
il faut construire son arbre (plus de 200 ms) et comparer directement (15 ms)
vaut mieux.

## Les vues incrémentales de ZC (`zc/views.zc`)

Deux vues déclarées (`count()` filtré et groupé), 16 470 268 lignes : changer une
ligne puis `sync()` prend 2,3 à 15 µs (4 passages) avec 3 lignes de code. Limites :
lignes synthétiques (pas lues du journal), comptes seulement (ni top 10 ni
différence), 9,1 Go de mémoire statique réservée (environ 550 octets par ligne),
3 Go résidents, et `--cflag=-mcmodel=large` obligatoire pour que ça se lie.

## Ce que ZC ne sait pas encore faire ici

1. **Lire un fichier sur plusieurs fils.** `par for` refuse `mmap_read` (appel
   externe) et la bibliothèque ne donne pas de tranche sur un fichier mappé.
   D'où `zc/host.c` (ouverture, mémoire, chronométrage, affichage). ZC seul
   (`zc/pure.zc`) : un fil, 139 ms pour compter « ERROR ».
2. **Pas de recherche d'octet SIMD.** En remplaçant dans le C généré
   `str_find_byte` par `memchr`, les codes passent de 202 à 138 ms et le top 10
   de 195 à 137 ms.
3. **Pas de multiplication 64×64→128.** En la remplaçant dans le C généré, la
   construction passe de 338 à 302 ms.

## Pièges du compilateur rencontrés

- `out.c[s] += per[i].c[s]` copie toute la structure de 4,8 Ko à chaque `s` :
  740 ms au lieu de 200.
- `par for` sous 1024 itérations tourne sur un seul fil, quelle que soit la
  taille de chaque itération : 65 ms au lieu de 21 sur la comparaison.
- `t[half + i] = ...` refusé dans `par for` (E5101) : passer la seconde moitié en
  tranche séparée.
- Des `while` corrects refusés (E5001), réécrits en `for` bornés avec `stop`.
- `zc --emit-lib` échoue sur le C qu'il génère (`-Werror=unused-variable`).
- `mmap_read` échoue au lieu de lire moins quand la demande dépasse la fin.
