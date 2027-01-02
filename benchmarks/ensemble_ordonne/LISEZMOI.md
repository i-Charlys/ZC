# Ensemble et table ordonnés : `std/ordered`

`std/ordered` donne à ZC un ensemble (`OrdSet`) et une table (`OrdMap`) de clés
`i64` gardées dans l'ordre : insertion, suppression, recherche, clé la plus
proche au-dessus ou au-dessous, lecture par intervalle. La structure est un
arbre B+ dont chaque nœud fait 512 octets, soit huit lignes de cache
(`csrc/zc_ordered.h`).

## Mesures

`ZC=../../bin/zc python3 mesure.py 3` compile le même travail en ZC, en Rust
(`BTreeSet`, `BTreeMap`) et en C, et donne la médiane de trois passes. C n'a pas
d'ensemble ordonné dans sa bibliothèque : le programme C est le treap à `malloc`
du banc `arbre` de facebench.

Machine : conteneur à 4 cœurs Intel Xeon (AVX-512). Rust et C avec
`target-cpu=native`, ZC gcc avec `--march native`, ZC clang avec
`--march x86-64-v4` (clang refuse `native` sur ce processeur virtuel).
Temps en millisecondes, mémoire maximale du processus en Mo.

### Ensemble (`ensemble.zc`, `ensemble.rs`, `ensemble.c`)

- `melange` : la clé est retirée si elle est là, ajoutée sinon, puis tout est
  relu dans l'ordre (le banc `arbre` de facebench).
- `cherche` : autant de recherches de clés au hasard.
- `parcours` : relectures complètes dans l'ordre.
- `croissant` : insertion des clés dans l'ordre dans des ensembles neufs.

| 1 000 clés, 3 M d'opérations | C gcc | C clang | Rust | ZC gcc | ZC clang |
|---|---|---|---|---|---|
| melange | 304 | 373 | 225 | 165 | 143 |
| cherche | 90 | 147 | 131 | 54 | 47 |
| parcours | 9 | 11 | 7 | 5 | 6 |
| croissant | 88 | 101 | 87 | 81 | 68 |

| 1 M de clés, 3 M d'opérations | C gcc | C clang | Rust | ZC gcc | ZC clang |
|---|---|---|---|---|---|
| melange | 3653 | 4320 | 871 | 452 | 393 |
| cherche | 2969 | 4267 | 780 | 239 | 192 |
| parcours | 278 | 326 | 55 | 14 | 14 |
| croissant | 769 | 801 | 194 | 128 | 101 |
| mémoire (Mo) | 47 | 48 | 38 | 21 | 21 |

| 10 M de clés, 30 M d'opérations | C gcc | C clang | Rust | ZC gcc | ZC clang |
|---|---|---|---|---|---|
| melange | 81287 | 90999 | 19155 | 12017 | 11264 |
| cherche | 75167 | 87573 | 18041 | 9736 | 6116 |
| parcours | 4490 | 4178 | 1767 | 388 | 383 |
| croissant | 9616 | 9501 | 2111 | 1475 | 1191 |
| mémoire (Mo) | 459 | 460 | 357 | 201 | 201 |

### Table (`table.zc`, `table.rs`)

- `compte` : compter les occurrences de clés au hasard (`ordmap_add` en ZC,
  `entry` en Rust).
- `intervalle` : additionner les comptes d'environ cent clés qui se suivent,
  à partir d'une clé au hasard.

| | Rust | ZC gcc | ZC clang |
|---|---|---|---|
| 1 000 clés : compte | 134 | 91 | 61 |
| 1 000 clés : intervalle | 30 | 42 | 31 |
| 1 M de clés : compte | 748 | 810 | 511 |
| 1 M de clés : intervalle | 234 | 117 | 107 |
| 1 M de clés : mémoire (Mo) | 45 | 38 | 38 |
| 10 M de clés : compte | 18882 | 14286 | 10960 |
| 10 M de clés : intervalle | 4969 | 2592 | 2364 |
| 10 M de clés : mémoire (Mo) | 435 | 365 | 365 |

## Où ZC n'est pas devant

Avec gcc, le compte à 1 M de clés est 8 % derrière Rust et les petits
intervalles sur 1 000 clés 40 % derrière. Avec clang les deux sont devant ou à
égalité. Chaque appel de la bibliothèque passe par une fonction et prend le
verrou de l'arbre : pour lire beaucoup de clés, il faut des morceaux assez
grands.

## Limites

- Clés et valeurs `i64` seulement.
- Le nombre maximal de clés est donné à l'ouverture. Seul l'espace d'adressage
  est réservé.
- Les nœuds libérés resservent à l'arbre, mais leur mémoire n'est rendue au
  système qu'à la fermeture.
- Pas d'accès partagé entre fils d'exécution sans attente : chaque appel prend
  le verrou de l'arbre.
