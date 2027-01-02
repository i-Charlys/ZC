# Colonnes a largeur adaptative (essai en C, hors compilateur)

Question : un entier 64 bits peut-il ne couter que les octets qu'il utilise, en s'appuyant
sur la memoire virtuelle ?

## Rangements compares
- `plat64`, `plat8` : colonnes ordinaires.
- `etages` : 8 plans d'un octet (petit octet de toutes les lignes, puis le suivant...).
- `blocs` : blocs de 4096 lignes, chacun `base + ecarts` sur 0, 1, 2, 4 ou 8 octets,
  elargis sur place de la fin vers le debut. 32 Ko reserves par bloc.
- `pages` : comme `blocs`, mais la page k de chaque bloc est rangee dans la region k.
  La region 0, toujours utilisee, est donc contigue comme une colonne u8.

## Resultats (2^27 lignes, Xeon Sapphire Rapids virtualise, un fil, gcc 13.3 -O3 -mavx2)
Mediane de 7 passes. RAM = VmRSS ajoutee par la colonne. Detail : `resultats_x86_64.csv`.

Valeurs de 0 a 199 :

| | u64 | u8 | etages | blocs | pages |
|---|---|---|---|---|---|
| RAM (Mo) | 1024 | 128 | 128 | 129 | 129 |
| somme (ms) | 55.5 | 6.8 | 7.1 | 12.2 | 7.4 |
| filtre (ms) | 54.3 | 6.7 | 7.3 | 14.1 | 8.0 |
| v[i] += y[i] (ms) | 64.7 | 7.6 (sans controle) | 8.4 (sans controle) | 17.3 | 11.4 |
| +1 partout (ms) | 64.5 | 7.4 | 8.8 | 0.02 | 0.02 |
| lecture au hasard (ns) | 6.6 | 5.3 | 13.1 | 18.8 | 18.2 |

Somme en ms / RAM en Mo, autres cas :

| cas | u64 | etages | pages |
|---|---|---|---|
| tout egal | 55.5 / 1024 | 7.0 / 128 | 0.02 / 0.9 |
| 1000000 a 1000199 | 55.3 / 1024 | 25.8 / 384 | 7.4 / 129 |
| -100 a 99 | 59.1 / 1024 | 76.0 / 1024 | 7.8 / 129 |
| 0 a 59999 | 59.1 / 1024 | 18.6 / 256 | 19.9 / 257 |
| 1 grande sur un million | 58.3 / 1024 | 7.9 / 131 | 8.4 / 133 |
| 1 grande sur 10000 | 59.0 / 1024 | 28.3 / 341 | 34.1 / 427 |
| 1 grande sur 100 | 58.7 / 1024 | 58.2 / 768 | 74.2 / 1025 |
| toutes grandes | 58.7 / 1024 | 74.9 / 1024 | 72.9 / 1025 |

## Ce qui a ete verifie
- `banc controle N` compare des operations au hasard (ecritures, descentes, montees,
  extremes i64, mises a jour de colonne, filtres autour des bornes) a un tableau temoin.
  Des versions volontairement fausses (recodage sans base, filtre decale d'un,
  addition sans annulation) sont bien refusees. ASan/UBSan : rien hors fuites voulues.
- Pages jamais ecrites (1 Gio) : RAM nulle ; premiere lecture 130 ms en pages de 4 Ko
  (17 ms en grandes pages), 2 Mo de tables de pages.
- Avec les grandes pages, un octet ecrit tous les 2 Mo materialise 1 Gio :
  les regions hautes doivent etre en `MADV_NOHUGEPAGE`.
- Elargissement d'un bloc : 3,9 us (8->16), 7,6 us (16->32), 16 us (32->64),
  une fois par bloc et par largeur. Un aller-retour 255/256 ensuite ne coute rien.
  Compte a rebours de 100000 dans une case : 18 recodages.
- Lecture au hasard en chaine (chacune attend la precedente) : 143 ns en u64, 159 ns en blocs.
- Deux fils ecrivant des lignes differentes du meme bloc, sans protection :
  748 manches sur 20000 abimees. Le partage entre fils doit suivre les blocs.

## Limites
- x86-64 seulement. Sur M1 (pages de 16 Ko), prendre des blocs de 16384 lignes
  (`-DBLK=16384`, verifie pour la justesse, pas mesure pour la vitesse).
- Rien ne retrecit tout seul : un bloc elargi le reste jusqu'a un recompactage (non ecrit).
- Quelques grandes valeurs frequentes (1 sur 100) elargissent tous les blocs.
- Pas de tranche `[]i64` possible sur une telle colonne.

## Dans ZC : `std/col`
`csrc/zc_col.h` reprend le rangement `pages` en C portable (SSE2 sur x86, NEON sur arm64),
et `std/col` l'expose : `col_open`, `col_push`, `col_set`, `col_get`, `col_sum` (verifiee),
`col_count_gt`, `col_add_all`, `col_bytes`. Tests : `csrc/test_col.c` (x86, et arm64 sous
qemu avec des blocs de 16384 lignes) et `tests/test_std_col.py`.

Mesure du coeur C (2^27 lignes, valeurs de 0 a 199, gcc -O3) : ajout 3 ns par ligne,
somme verifiee 8 ms (colonne i64 avec un controle par ligne : 119 ms), comptage 14 ms.
Depuis ZC, chaque appel traverse une frontiere C et prend le verrou de la colonne :
une boucle de `col_get` coute donc bien plus qu'un tableau.

## Depuis un programme ZC (2^24 lignes, petites valeurs)
Par appel de bibliotheque (`depuis_zc/lecture.zc` pour la lecture au hasard) :

| | `std/col` | colonne i64 |
|---|---|---|
| somme, une passe | 0,74 ms | 19 ms (boucle de table) |
| filtre | 0,65 ms | 25 ms (boucle de table) |
| +1 partout | 0,02 ms | 14 ms |
| boucle `col_get` case par case | 18 ns | 1,1 ns (boucle de table) |
| lecture au hasard | 19 ns | 11 ns (tranche) |
| lecture puis ecriture au hasard | 38 ns | 11 ns (tranche) |

Le gain des operations sur toute la colonne tient ; il disparait case par case (appel C et
verrou a chaque fois). D'ou le parcours par paquets fait par le compilateur.

## Choix automatique pour les tables
Une colonne `i64`, `i32` ou `u32` passe en blocs quand la table n'est que remplie (`spawn`), comptee et
parcourue par `for`, sans vue, invariant, `par`, `#[task]`, `zc_reload` ni
`run_until_idle`, avec au moins 65536 lignes, et que **toutes** les boucles qui la lisent
ou l'ecrivent vont plus vite en blocs (dans une phase aussi : une telle boucle ne se calcule
pas par situation). Sinon elle reste en tableau simple. `--dump-columns` dit pourquoi,
`--no-block-columns` coupe tout.

Vont plus vite (`zclang/block_loops.py`), la fenetre du bloc repondant sans lire les lignes :

* `s += e.x`, `s -= e.x * 3`, `s += e.hp as i64`, `if e.k > 0 { s += e.x }` : un test de depassement pour
  512 lignes, puis un noyau sur les ecarts du bloc ; s'il ne passe pas, la boucle ecrite,
  qui s'arrete a la meme ligne ;
* `e.x += k`, `e.x -= k`, `e.x = e.x +% k` : un bloc dont aucune valeur ne sort du type
  ne change que sa base ; sinon une passe sur ses ecarts (un `u32` enroule toujours, un
  `i32` qui enroule passe en base = minimum du type, ou l'ajout enroule comme les valeurs).

Tout le reste (borne avec `if`, `e.x += e.v`, `e.a = e.b + e.c`, produit de deux colonnes,
appel) etait jusqu'a 2,8 fois plus lent en blocs et reste donc en tableaux simples.

2^20 lignes, une passe (gcc 13.3 -O3, un coeur, machine virtuelle). Petites : 0..199.
Moyennes : 0..10^6. Grandes : 0..2^38.

| ms par passe | `i64` | petites | moyennes | grandes |
|---|---|---|---|---|
| `s += e.x` | 0,46 | 0,03 | 0,17 | 0,44 |
| compter avec un `if` | 0,50 | 0,04 | 0,16 | 0,47 |
| somme filtree par une autre colonne | 0,62 | 0,27 | 0,30 | 0,69 |
| `e.x += 1` | 0,35 | 0,00 | 0,00 | 0,36 |

Le seul cas encore plus lent qu'un tableau simple : la somme filtree sur des valeurs
etalees au-dela de 2^32 dans un bloc (environ 25 % ; les pages d'un bloc de 8 octets ne se
suivent pas en memoire).

`tests/test_block_loops.py` tire des programmes au hasard, avec des sommes posees pile a
la limite de `i64` et un cran apres, et compare a un modele Python et a
`--no-block-columns` (meme sortie, meme message d'arret).

Colonnes de 32 bits, 2^20 lignes, ms par passe (blocs / tableau simple). Petites : 0..199.
Moyennes : 0..30000. Grandes : 0..2*10^9. `i32` et `u32` donnent les memes chiffres pour
les lectures ; `e.x += 1` en tableau simple coute 0,29 en `i32` (teste) et 0,14 en `u32`.

| `i32` | petites | moyennes | grandes | tableau simple |
|---|---|---|---|---|
| `s += e.x as i64` | 0,03 | 0,08 | 0,16 | 0,49 |
| somme filtree | 0,25 | 0,26 | 0,32 | 0,57 a 0,62 |
| compter avec un `if` | 0,05 | 0,11 | 0,16 | 0,50 a 0,54 |
| `e.x += 1` | 0,004 | 0,006 | 0,005 | 0,29 |
| `e.x = e.x +% 1500000000` | 0,15 | 0,13 | 0,14 | 0,14 |

Dans une phase, reglages par defaut : 1 M lignes, 2000 tours de `e.age += 1; e.hp += 2`,
3 ms en blocs contre 1505 ms en tableaux simples.

Une colonne ne demande les grandes pages qu'apres 2 Mi lignes : 8 colonnes de capacite
100 M avec 1000 lignes chacune prennent 0,4 Mo au lieu de 16.

## Face au C simple

Memes boucles, 2^20 lignes, valeurs 0..199, ms par passe (gcc 13.3 et clang 18 en `-O3`,
meme machine). Le C garde des tableaux `int64_t` (ou `uint8_t` ecrits a la main), sans
test de depassement, sauf la ligne « verifie » ; ZC les verifie toujours.

| boucle | C `int64_t` gcc / clang | C `uint8_t` gcc / clang | ZC blocs | ZC tableau |
|---|---|---|---|---|
| `s += x` | 0,29 / 0,29 | 0,14 / 0,14 | 0,03 | 0,31 |
| compter `x > 100` | 0,36 / 0,46 | 0,15 / 0,39 | 0,05 | 0,38 |
| somme filtree par une autre colonne | 0,75 / 0,57 | 0,70 / 0,32 | 0,26 | 0,63 |
| la meme, verifiee | 0,93 / 0,58 | | | |
| `x += 1` | 0,29 / 0,29 | 0,017 / 0,017 | 0,004 | 0,34 |

Les blocs passent sous le C 8 bits ecrit sans intrinseques : leur somme d'octets emploie
`psadbw`, et leur `+=` ne change qu'une base (le C 8 bits enroule a 255, ZC non). Les
sommes sur tableaux simples sont au niveau du C 64 bits (section suivante).

## Sommes sur tableaux ordinaires

Une boucle de table faite de sommes (`s += e.x`, `s -= e.x * 3`, `if e.v > 127 { s += e.x }`,
`if e.x > 100 { s += 1 }`, un accumulateur par somme) teste le depassement une fois pour
1024 lignes au lieu d'une fois par ligne, et le compilateur C la vectorise. Pour une colonne
`i64` lue seule, le test est un `|valeur| < 2^52` fait d'un ajout et d'un OU. Un paquet qui
echoue reprend ligne par ligne et s'arrete a la meme ligne. Avant, la somme filtree coutait
1,47 ms.

`python3 sommes_tables.py --no-block-columns` (2^20 lignes, ms par passe, gcc 13.3 et clang
18 en `-O3`). Petites valeurs : 0..127. Grandes : 0..2^38 (`i64`), 0..2*10^9 (32 bits). Le
filtre garde la moitie des lignes, au hasard. « verifie » : le C teste aussi le depassement.

| boucle | ZC | gcc | gcc verifie | clang | clang verifie |
|---|---|---|---|---|---|
| `i64` somme, petites | 0,31 | 0,27 | 0,36 | 0,28 | 0,34 |
| `i64` comptage, petites | 0,37 | 0,36 | 0,47 | 0,46 | 0,48 |
| `i64` filtree, petites | 0,62 | 0,82 | 0,77 | 0,58 | 0,58 |
| `i64` somme, grandes | 0,33 | 0,29 | 0,34 | 0,29 | 0,34 |
| `i64` comptage, grandes | 0,44 | 0,37 | 0,45 | 0,44 | 0,47 |
| `i64` filtree, grandes | 0,62 | 0,82 | 0,78 | 0,58 | 0,57 |
| `i32` somme | 0,16 | 0,16 | 0,30 | 0,17 | 0,29 |
| `i32` comptage | 0,17 | 0,16 | 0,54 | 0,21 | 0,50 |
| `i32` filtree | 0,33 | 0,82 | 0,83 | 0,42 | 0,40 |
| `u32` somme | 0,15 | 0,15 | 0,29 | 0,14 | 0,29 |
| `u32` comptage | 0,19 | 0,19 | 0,65 | 0,25 | 0,50 |
| `u32` filtree | 0,36 | 0,82 | 0,84 | 0,43 | 0,60 |

## Ecritures sur tableaux ordinaires

Le `+ - *` verifie des `i32` passe par le drapeau de debordement du processeur (avant :
elargissement en 64 bits et deux comparaisons). Et une boucle faite de `e.x += t` ou
`e.x -= t` sur des colonnes `i32`, `t` etant une constante, un local ou une colonne que la
boucle n'ecrit pas, avec ou sans `if colonne op valeur`, ecrit 1024 lignes d'un coup en
notant tout debordement ; s'il y en a un, elle remet le paquet comme avant et le refait
ligne par ligne, qui s'arrete a la meme ligne avec le meme message.

`python3 ecritures_tables.py all --no-block-columns` (2^20 lignes, ms par passe, memes
compilateurs).

| boucle `i32` | ZC avant | ZC | gcc | gcc verifie | clang | clang verifie |
|---|---|---|---|---|---|---|
| `x += k` | 0,44 | 0,18 | 0,15 | 0,31 | 0,14 | 0,29 |
| `if v > 127 { x += a }` | 0,83 | 0,44 | 0,82 | 0,80 | 0,47 | 0,60 |
| `if a > 7 { x -= 1 }` | 0,55 | 0,30 | 0,43 | 0,47 | 0,41 | 0,50 |
| `x *= k` | 0,39 | 0,30 | 0,17 | 0,31 | 0,17 | 0,30 |
| `x = a * b + c` | 0,72 | 0,60 | 0,58 | 0,66 | 0,58 | 0,66 |
| `x += b * c` | 0,65 | 0,55 | 0,43 | 0,60 | 0,43 | 0,63 |

En `i64`, les six boucles sont deja au niveau du C verifie, le plus souvent aussi du C sans
test (la memoire limite) : rien a gagner par paquet. `x *= k`, `a * b + c` et `x += b * c`
restent une par une : un test par paquet avant d'ecrire, essaye en C, y gagnait 20 % au mieux
et seulement pour des valeurs sous 2^15.

## Deja vu ailleurs
ZC avait deja `ZcFor64Array` (`zc_ultra_mem.h`) : base + ecarts en bits par blocs de 64,
construit une fois, sans ecriture.
Plans d'octets avec arret anticipe : ByteSlice (SIGMOD 2015). Base + ecarts par bloc :
technique classique de compression de colonnes. Je n'ai pas trouve la combinaison avec
des pages jamais ecrites et des plans de pages, apres une recherche rapide seulement.
