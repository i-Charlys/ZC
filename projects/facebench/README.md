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

## C. Calcul et accès dispersés, code simple (ms)

Mêmes boucles écrites simplement dans `calcul/k.c`, `k.rs`, `go/k.go` et
`k.zc`, mêmes réponses, médianes de 5 sur la VM.

| | C gcc | C clang | Rust | Rust avec contrôle | Go | ZC (gcc) | ZC (clang) |
|---|---:|---:|---:|---:|---:|---:|---:|
| somme de produits d'entiers | 21 | 24 | 26 | 69 | 46 | **19** | **20** |
| produit de matrices (flottants) | 6 | 10 | 12 | 12 | 38 | 10 | 6 |
| lectures à des places imprévisibles | 49 | 45 | 49 | 49 | 50 | 51 | 49 |
| histogramme | 114 | 112 | 114 | 114 | 113 | 114 | 112 |
| suite de Syracuse | 214 | 130 | 135 | 198 | 228 | **46** | **38** |

Options : `gcc` et `clang` `-O3 -march=native`, Rust `opt-level=3
target-cpu=native codegen-units=1` (avec contrôle : `-C overflow-checks=on`),
Go `GOAMD64=v3`, ZC `--march native` avec `--cc gcc` ou `--cc clang`. Sans
`--cc`, ZC prend clang quand il est installé, et gcc sinon.

- ZC arrête le programme sur un dépassement d'entier. C, Go et Rust en release
  ne le font pas. À contrôle égal (Rust avec contrôle), ZC est devant sur la
  somme (19 contre 69) et sur les matrices avec clang (6 contre 12).
- La somme de produits était à 58 ms ; elle est vérifiée par blocs de 1024
  depuis.
- Syracuse était à 232 ms. Le compilateur reconnaît une boucle dont chaque
  élément tourne un nombre de fois qui dépend des données, et en mène plusieurs
  de front dans des vecteurs : un élément fini cède sa place au suivant. Un
  programme qui déborde s'arrête au même endroit qu'avant : la version en
  parallèle abandonne sans rien écrire et la boucle ordinaire refait le travail.
  Aucun des trois autres compilateurs ne le fait sur ce code. Cela demande x86
  avec AVX2 (81 ms sans `--march`, l'AVX2 étant détecté à l'exécution) ; sur
  ARM la boucle reste ordinaire. La forme reconnue est étroite : des variables
  `i64`, une boucle intérieure à nombre de tours maximal fixe, et des sommes.
- La somme de produits était derrière C (28 à 31 ms) à cause du contrôle. ZC
  la calcule maintenant avec ses propres vecteurs : chaque paquet de facteurs
  est seulement comparé à une plage, qui s'ajuste aux données, et un paquet qui
  en sort est recompté à part. Sous 2^31, la multiplication 32 bits donne le
  produit exact et coûte trois fois moins. Sur des valeurs jusqu'à 40 bits,
  avec ou sans grandes valeurs isolées, ZC mesure 16 à 21 ms avec clang et 22 à
  27 avec gcc, contre 20 à 24 en C ; sans `--march native`, 17 à 27 contre 44 à
  55. Quand aucune borne ne prouve que la somme tient, la boucle contrôlée
  s'exécute, plus lente, et s'arrête au même endroit qu'avant.
- Le produit de matrices faisait 41 ms avec gcc : il testait le calcul des
  positions à chaque tour. Le compilateur teste maintenant une fois, avant la
  boucle, que les bornes et les variables lues sont sous 2^31, ce qui suffit à
  prouver ces calculs sans débordement ; sinon la boucle contrôlée s'exécute.
  Reste 10 contre 6 en C gcc.
- Lectures dispersées sur 1 Gio (128 M d'entiers, 16 M d'indices au hasard,
  mesure faite dans un autre travail sur la même VM) : C 1,16 à 1,20 s, Rust
  1,14 à 1,21 s, ZC 1,20 s. Une version de ZC qui demande des grandes pages
  (pas encore dans cette branche) descend à 0,53 à 0,56 s, et le C qui les
  demande lui-même (`madvise(MADV_HUGEPAGE)`, une ligne) fait 0,56 à 0,59 s : le
  gain vient des pages, pas du langage.
- Compiler la version ZC du banc prend 2,4 s, contre 0,4 s en C, 2,9 s en Go et
  6 s en Rust (compilations propres). ZC passe par gcc : il ne peut pas être
  plus rapide que C ici.
- Exécutable sans symboles : C 27 Ko, ZC 68 Ko (il embarque son tri), Rust
  470 Ko, Go 1,7 Mo. La mémoire est la même dans les quatre.

### Perdu aujourd'hui : une phase sur une table d'un million de lignes

1 M de lignes toutes différentes, 2000 tours : C 0,55 s, ZC 24 s sur `main`.
Chaque accès à une colonne appelait `memcpy` avec une taille connue seulement à
l'exécution. La correction donne 0,61 s sur la branche
`claude/project-thread-hgcn00`, pas encore fusionnée. Mesure faite sur une autre
machine de travail, pas reprise ici.

## D. Boucle de calcul lourde (`m1/`), et la carte graphique

Le banc de la carte graphique : 8 388 608 entiers, 256 tours de calcul chacun.
`m1/gen.py` écrit les mêmes calculs en C, Rust, Go et ZC, `m1/run.sh` les
mesure. Sur la VM (x86 AVX-512, 4 cœurs), ms, même empreinte partout :

| | C | Rust | Go | ZC |
|---|---:|---:|---:|---:|
| écrit simplement (un élément après l'autre) | 174 | 175 | 497 | 174 |
| réécrit à la main (128 éléments de front) | 27 | 27 | 142 | 29 |

Options sur la VM : C `gcc -O3 -march=native -fopenmp`, Rust `opt-level=3`,
`target-cpu=native`, `codegen-units=1`, Go `go build` (`GOAMD64=v3` ne change
rien ici), ZC `zc --march native` (gcc `-O3`). Sur le M1, `-mcpu=native`.

Sans l'option pour le processeur, ZC passe de 174 à 520 ms (simple) et de 29 à
235 ms (par voies), et le C écrit pareil fait les mêmes temps : c'est le réglage
par défaut de gcc, qui vise tous les processeurs x86.

- La réécriture donne 6 fois, dans les trois langages compilés par vecteurs. Le
  compilateur Go ne vectorise pas.
- En ZC, la version réécrite restait sur un élément à la fois. Le compilateur
  prévient maintenant gcc quand les tours d'une boucle sont indépendants. En C
  il faut l'écrire à la main (`#pragma GCC ivdep`).

Sur le Mac mini M1 (4 cœurs rapides, 4 lents, 8 fils, médianes de 9, deux
passes concordantes sauf mention, rustc 1.95.0, gcc 15.2.1, Go 1.27.5), ms :

| | C | Rust | Go | ZC |
|---|---:|---:|---:|---:|
| simple, parts égales | 147 | 152 | 564 | 147 |
| simple, paquets à la demande | 120 | 125 | 492 | 120 |
| par voies, parts égales | 46 | 57 | 158 | 47 |
| par voies, paquets à la demande | 27 | 34 à 38 | 130 | 30 |

- ZC est 11 % derrière le C écrit par voies (30 contre 27 ms), et à égalité en
  code simple. Sur les 4 cœurs rapides seuls : 36,5 contre 34,6.
- La carte graphique du M1 fait le même calcul en 23,7 ms (ZC, mesure du fil
  de la carte) : 1,25 fois mieux que ZC par voies, et non 6 fois comme face au
  code simple en parts égales (149 ms). Du C avec Vulkan écrit à la main ferait
  au moins aussi bien que ZC sur la carte.
- gcc et rustc ne font pas ce regroupement depuis le code simple ; ZC le fait
  maintenant (voir plus bas).

Sur un i7-12700K (autre fil, options natives) : ZC simple 38 ms, ZC par voies
11, C par voies 10. Les versions C et Rust d'alors rendaient une mauvaise
empreinte à 20 fils en parts égales (parts non multiples de la largeur des
voies, corrigé depuis) ; cette ligne-là serait à remesurer.

### Regroupement automatique : ZC devant le C simple

Écrit par le fil de la carte graphique (`zclang/lanes.py`, branche
`claude/project-thread-jrwjbt`, pas encore dans cette branche). Le même code ZC
simple, sans rien réécrire, ms :

| | C simple | ZC simple | C écrit à la main |
|---|---:|---:|---:|
| Mac mini M1, 8 fils (commit e69ae04) | 120 | 31 | 27 |
| VM x86, 4 cœurs (commit 1ecddcb) | 174 | 61 à 65 | 27 |

Depuis 1ecddcb, le compteur de boucle peut être sur 64 bits
(`par for i in 0..out.len`) s'il ne sert qu'à indexer ; la mesure M1 date
d'avant, avec un compteur 32 bits. La documentation de cette branche dit quand
une boucle n'est pas regroupée.

## E. Autres domaines, code simple (ms)

`domaines/d.{c,rs,zc}`, `domaines/go/d.go`, lancés par `domaines/run.sh` :
mêmes réponses, médianes de 5 sur la VM, mêmes options qu'en C.

| | C gcc | C clang | Rust | Rust avec contrôle | Go | ZC (gcc) | ZC (clang) |
|---|---:|---:|---:|---:|---:|---:|---:|
| tri de 4 M d'entiers, 3 fois | 245 | 235 | 228 | 231 | 1003 | 246 | 225 |
| table de hachage écrite à la main | 423 | 385 | 402 | 425 | 424 | 463 | 415 |
| découpage d'un texte de 64 Mio | 125 | 104 | 120 | 144 | 128 | 123 | 110 |
| 200 000 lignes JSON, champ cherché à la main | 3 | 3 | 6 | 7 | 6 | 6 | 6 |
| les mêmes avec un analyseur JSON de la bibliothèque | - | - | - | - | 80 | 13 | 11 |
| 40 arbres de 131 000 nœuds | 91 | 101 | 91 | 99 | 101 | 13 | 22 |
| `fib` récursif | 13 | 22 | 17 | 41 | 37 | 0 | 0 |
| 3 M de pgcd | 208 | 161 | 161 | 161 | 207 | 206 | 161 |
| compilation | 173 | 90 | 520 | 284 | 95 à 1000 | 2032 | 1808 |

- Tri : le C est le même algorithme que celui de `std/sort`, porté à la main
  sans contrôle. Avec `qsort` et sa fonction de comparaison, le C mettait
  1,5 s, ce qui ne comparait rien. Le tri ZC (gcc) faisait 610 ms avant que les
  contrôles de débordement de la partition soient retirés par le test à
  l'entrée de la boucle.
- Arbres : ZC les range dans un tableau (pas de tas), les trois autres
  allouent nœud par nœud. La méthode n'est pas la même. ZC déplie lui-même de
  deux niveaux une récursion à deux appels, ce que gcc faisait déjà et pas
  clang.
- `fib` : le compilateur ZC remplace cette récursion par une boucle.
- Go garde un cache de compilation, d'où l'écart entre deux mesures.
- Trois programmes courants sont refusés par ZC : le pgcd d'Euclide écrit avec
  `while`, le parcours récursif d'un arbre rangé par numéros (il faut passer la
  profondeur), et un document JSON de plus de 512 éléments avec `std/json`.

### Les défaites, de la pire à la moins grave

1. Compilation : 1,6 à 1,8 s (2,0 s auparavant), contre 0,1 à 0,5 s en C et
   Rust. Le début du C produit (le runtime) est maintenant compilé d'avance une
   fois pour gcc, ce qui retire 0,25 s. Restent environ 0,9 s de ZC lui-même,
   écrit en Python, et 0,9 s de gcc sur 7 800 lignes de C produit, dont le tri
   et l'analyseur JSON de la bibliothèque, recompilés à chaque fois.
2. Programmes refusés (les trois ci-dessus).
3. Table d'un million de lignes : corrigée sur une autre branche, pas fusionnée.
4. Exécutable : 68 Ko contre 27 en C (ZC embarque son tri).
5. Champ JSON cherché à la main : 6 ms contre 3 (mesure trop courte pour
   conclure davantage).
6. Produit de matrices avec gcc : 10 ms contre 6 (contrôles restants).
7. Tri avec gcc : 246 ms contre 228 en Rust (clang : 225).
8. Table de hachage : 415 à 463 contre 385
   à 423 (contrôles de débordement et d'indice).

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
