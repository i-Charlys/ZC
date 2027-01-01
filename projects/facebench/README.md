# ZC face à C, Rust et Go sur un journal de 1 Gio

`./run.sh /tmp/fb` construit tout, génère deux journaux de 1 Gio (le second a
20 octets modifiés en place) et mesure. Les quatre programmes impriment les mêmes
réponses et la même empreinte racine, vérifié par `cmp`. La version ZC est
entièrement en ZC (`zc/bench.zc` et `zc/kernels.zc`), sans hôte en C.

Machine : VM cloud, Xeon (AVX-512) 4 cœurs, 15 Go. gcc 13.3 `-O3 -march=native`,
rustc 1.100.1 (`target-cpu=native`, LTO), Go 1.27.5 (`GOAMD64=v3`), ZC 4.5.0
(gcc). Fichiers déjà en mémoire sauf mention, 4 fils. Chaque valeur des tables A
et B est la médiane de 5 passages alternés (C, Rust, Go, ZC, puis on recommence).
Des écarts de moins de 5 % sur une VM comme celle-ci sont des égalités.

## A. Usage ordinaire : chaque question relit le fichier (ms)

| | C | Rust | Go | ZC |
|---|---:|---:|---:|---:|
| compter « ERROR » | 23.0 | 22.3 | 85.5 | 22.3 |
| compter par code | 137 | 114 | 137 | 128 |
| 10 requêtes les plus lentes | 145 | 127 | 138 | 126 |
| trouver où deux versions diffèrent | 16.5 | 16.9 | 17.3 | 18.5 |

Outils : C = AVX2 écrit à la main + `memchr` + OpenMP ; Rust = `memchr` + rayon ;
Go = `bytes` + goroutines ; ZC = `u8x32_eq` / `u8x32_movemask`, `std/bytes` et
`par for`.

ZC perd encore deux lignes :

- **Compter par code** : Rust est devant d'environ 12 %. Le chiffre ZC varie de
  112 à 129 ms selon ce que gcc choisit d'inliner ; avec `--flto` ou clang, cette
  ligne descend à 115 ms mais le top 10 remonte à 129.
- **Comparer deux fichiers** : 1 à 2 ms de plus. La version ZC n'arrête pas les
  autres fils dès qu'une différence est trouvée (pas de drapeau atomique).
  Le parcours est limité par la mémoire : on peut viser l'égalité, pas mieux.

À froid (processus entier, caches vidés) : compter = C 406, Rust 422, Go 503,
ZC 406 ms ; construire l'arbre = C 489, Rust 554, Go 557, ZC 495 ms.

## B. Le même arbre de réponses partielles dans les quatre

Morceaux de 64 Kio coupés sur les fins de ligne ; chaque nœud garde empreinte,
compte, codes et top 10.

| | C | Rust | Go | ZC |
|---|---:|---:|---:|---:|
| construire, 4 fils (ms) | 221 | 307 | 308 | 220 |
| construire, 1 fil (ms, 1 passage) | 877 | 1139 | 1290 | 850 |
| après 20 octets modifiés (µs) | 43 | 65 | 64 | 43 |
| trouver la différence (µs) | 2.4 | 3.2 | 4.8 | 0.2 |
| arbre en mémoire (Mo) | 83 | 85 | 83 | 83 |

**La dernière ligne de temps n'est pas une victoire.** C, Rust et Go cherchent
la différence dans le dernier morceau octet par octet ; ZC le fait par 32 octets.
Une copie du C avec la même recherche AVX2 donne aussi 0.2 µs (essai hors de ce
dossier, le C d'ici est inchangé). ZC est donc à égalité avec C.

Conditions à ne pas oublier : le programme reste en mémoire avec son arbre, on
lui dit où le fichier a changé, et la modification ne déplace pas les octets
(pas d'insertion). Si la seconde version arrive sans qu'on sache ce qui a changé,
il faut construire son arbre (plus de 200 ms) et comparer directement (17 ms)
vaut mieux.

## C. Calcul et accès dispersés, face à C seul (ms)

`calcul/k.zc` et `calcul/k.c`, mêmes boucles, mêmes réponses, 3 passages.
`gcc -O3 -march=native -o kc k.c` et `zc k.zc -o kz --march native`.

| | C | ZC |
|---|---:|---:|
| somme de produits d'entiers | 21 | 29 |
| produit de matrices (flottants) | 6 | 37 |
| lectures à des places imprévisibles | 48 | 49 |
| histogramme | 114 | 114 |
| suite de Syracuse | 214 | 237 |

- ZC arrête le programme sur un dépassement d'entier, C non. La somme de
  produits était à 58 ms ; elle est vérifiée par blocs de 1024 depuis. Avec
  `+%` et `*%` (sans vérification), ZC fait 21 ms comme C.
- Le produit de matrices garde des contrôles d'index dans la boucle intérieure
  (9 ms avec `i *% n +% j`). Corrigé dans la
  [PR 9](https://github.com/i-Charlys/ZC/pull/9), pas encore dans cette branche :
  compilé avec elle, le même programme fait 6 ms, comme C.
- Compiler la version ZC du banc prend 3,0 s, contre 0,4 s en C, 2,9 s en Go et
  6 s en Rust (compilations propres). ZC passe par gcc : il ne peut pas être
  plus rapide que C ici.
- Exécutable sans symboles : C 27 Ko, ZC 68 Ko (il embarque son tri), Rust
  470 Ko, Go 1,7 Mo. La mémoire est la même dans les quatre.

## D. Boucle de calcul lourde (`m1/`), et la carte graphique

Le banc de la carte graphique : 8 388 608 entiers, 256 tours de calcul chacun.
`m1/gen.py` écrit les mêmes calculs en C, Rust, Go et ZC, `m1/run.sh` les
mesure. Sur la VM (x86 AVX-512, 4 cœurs), ms, même empreinte partout :

| | C | Rust | Go | ZC |
|---|---:|---:|---:|---:|
| écrit simplement (un élément après l'autre) | 174 | 175 | 497 | 174 |
| réécrit à la main (128 éléments de front) | 27 | 27 | 142 | 29 |

- La réécriture donne 6 fois, dans les trois langages compilés par vecteurs. Le
  compilateur Go ne vectorise pas.
- En ZC, la version réécrite restait sur un élément à la fois. Le compilateur
  prévient maintenant gcc quand les tours d'une boucle sont indépendants. En C
  il faut l'écrire à la main (`#pragma GCC ivdep`).
- Parts égales et paquets à la demande font le même temps ici (4 cœurs
  identiques). Sur le M1, qui a 4 cœurs lents et 4 rapides, c'est à mesurer.
- Sur le M1, le fil de la carte graphique a mesuré la version simple en ZC :
  149 ms sur 8 cœurs (parts égales), 23,7 ms sur la carte. Les versions
  ci-dessus n'y ont pas encore tourné : le rapport de 6 entre carte et
  processeur vaut pour le code simple seulement. Du C avec Vulkan écrit à la
  main ferait au moins aussi bien que ZC sur la carte.

## Les vues incrémentales de ZC (`zc/views.zc`)

Deux vues déclarées (`count()` filtré et groupé), 16 470 268 lignes : changer une
ligne puis `sync()` prend 2,3 à 15 µs selon les passages. Limites : lignes
synthétiques (pas lues du journal), comptes seulement (ni top 10 ni différence),
9,1 Go de mémoire statique réservée (environ 550 octets par ligne), 3 Go
résidents, et `--cflag=-mcmodel=large` obligatoire pour que ça se lie.

## Ce qu'il a fallu ajouter à ZC

- `std/bytes` : `bytes_map` (fichier mappé en tranche), `bytes_find`,
  `bytes_mismatch`.
- `u8x32_eq`, `u8x32_movemask` (et 16 octets), `u64_trailing_zeros`,
  `u64_mul_hi`.
- `raw_slice` (dans un bloc `raw`) : voir une zone d'arène comme une tranche de
  structures.
- `s[i].champ[k]` sur une tranche de structures ne copie plus la structure
  entière (4,8 Ko ici, en lecture comme en écriture).
- `zc --emit-lib` n'échoue plus sur son propre C (`-Werror=unused-variable`).

## Limites restantes

- `par for` sous 128 itérations reste sur un seul fil si chaque itération n'a
  pas de boucle. Avec une boucle (la comparaison et les codes ici), il est
  réparti : le découpage en 128 morceaux de ce banc n'est plus nécessaire.
- Les tranches ont une longueur sur 32 bits : pas de fichier de 4 Gio ou plus.
- La mémoire de l'arbre passe par `raw { raw_slice }`, donc hors des
  vérifications du compilateur.
- Le compilateur refuse des programmes corrects : `t[half + i]` dans `par for`
  (E5101), `&t[j]` et `&t[2 * j]` de la même tranche (E2012), certains `while`
  (E5001) réécrits en `for` bornés.
- Code plus long : environ 540 lignes de ZC contre 270 en C, 320 en Rust et 430
  en Go. Le style compte beaucoup (le C est écrit serré).
