# Six programmes ordinaires, choisis avant d'être mesurés

Liste et règles fixées avant toute mesure, pour ne pas choisir ce qui arrange ZC.

| nom | ce que fait le programme | petite taille | grande taille |
|---|---|---|---|
| `mots` | découper un texte en mots et compter chacun (table de hachage de chaînes) | 1 M de mots, 1 000 différents | 20 M de mots, 500 000 différents |
| `chaines` | trier des chaînes de 5 à 20 lettres | 100 000 | 3 M |
| `ncorps` | gravitation entre tous les corps, en `f64` | 5 corps, 5 M de pas | 2 000 corps, 10 pas |
| `graphe` | parcours en largeur d'un graphe au hasard, 8 arêtes par sommet | 10 000 sommets, 500 départs | 2 M de sommets, 5 départs |
| `file` | file de priorité (tas binaire) : retirer le plus petit, en remettre un | 1 000 éléments, 10 M d'opérations | 1 M d'éléments, 10 M d'opérations |
| `allocs` | table à chaînage : un petit bloc alloué à l'ajout, libéré au retrait | 10 000 clés, 10 M d'opérations | 2 M de clés, 10 M d'opérations |

Règles :

- Chaque langage écrit le programme simplement, comme on l'écrirait sans penser
  à la mesure : la bibliothèque standard quand elle a ce qu'il faut, sinon le
  code à la main.
- ZC n'est pas adapté aux optimisations de son compilateur. Ce qu'il refuse
  compte comme une perte, noté avec la forme qu'il a fallu écrire à la place.
- Les trois versions impriment les mêmes réponses, sinon la mesure ne vaut rien.
- Seul le travail est chronométré, pas la fabrication des données.
- C en `gcc` et `clang` `-O3 -march=native`, Rust `opt-level=3
  target-cpu=native`, avec et sans contrôle de débordement, ZC `--march native`
  avec `--cc gcc` et `--cc clang`. Médiane de 5 passages alternés.

## Résultats

VM Xeon AVX-512 à 4 cœurs, gcc 13.3, clang 18.1, rustc 1.100.1. Temps en ms,
médiane de 5. Pour les relancer : `ZC=../../../bin/zc ./run.sh`.

| programme | C gcc | C clang | Rust | Rust vérifié | ZC gcc | ZC clang |
|---|---|---|---|---|---|---|
| mots_petit | 188 | 191 | 218 | 218 | 304 | 277 |
| mots_grand | 931 | 858 | 1929 | 1979 | 1180 | 1110 |
| chaines_petit | 209 | 204 | 54 | 54 | 191 | 199 |
| chaines_grand | 1036 | 981 | 355 | 352 | 1146 | 1233 |
| ncorps_petit | 343 | 342 | 443 | 442 | 358 | 341 |
| ncorps_grand | 108 | 108 | 109 | 109 | 109 | 108 |
| graphe_petit | 113 | 106 | 122 | 122 | 130 | 134 |
| graphe_grand | 1092 | 1022 | 1178 | 1235 | 1294 | 1457 |
| file_petit | 468 | 460 | 235 | 219 | 507 | 532 |
| file_grand | 1314 | 1230 | 1614 | 1609 | 1425 | 1446 |
| allocs_petit | 157 | 196 | 212 | 208 | 122 | 154 |
| allocs_grand | 805 | 866 | 961 | 944 | 366 | 467 |

`allocs` ne compare pas la même chose : ZC n'a pas de tas, ses blocs viennent
d'un tableau avec une liste des blocs libérés. Le même procédé écrit en C prend
106 ms (gcc) ou 130 (clang) en petit, 256 ou 295 en grand. C'est donc une perte
pour ZC, pas une victoire.

## Toutes les pertes

Meilleur ZC contre le meilleur des autres, de la plus grosse à la plus petite.

| programme | écart | contre | cause |
|---|---|---|---|
| chaines_petit | 3,5 fois | Rust | pas de tri de chaînes dans la bibliothèque ZC : tri par fusion écrit à la main |
| chaines_grand | 3,3 fois | Rust | pareil (ZC reste à 1,17 fois C) |
| file_petit | 2,3 fois | Rust | pas de file de priorité dans la bibliothèque ; celle de Rust a un meilleur retrait que le tas de manuel |
| mots_petit | 1,47 fois | C | même code qu'en C, cause pas encore cherchée |
| allocs_grand | 1,43 fois | C avec le même procédé | cause pas encore cherchée |
| mots_grand | 1,29 fois | C | même code qu'en C |
| graphe_grand | 1,27 fois | C | même code qu'en C ; ZC avec clang est plus lent encore (1457) |
| graphe_petit | 1,23 fois | C | pareil |
| file_grand | 1,16 fois | C | même code qu'en C |
| allocs_petit | 1,15 fois | C avec le même procédé | |

## Ce que ZC a refusé ou raté

- `while` refusé (E5001) dès que le compilateur ne voit pas la variable qui
  progresse : cinq programmes sur six ont dû passer à `for ... { if ... break }`.
- `push` et `pop` sont des noms réservés.
- Pas de `sqrt` : il faut déclarer celui de C.
- Pas de table de hachage, de file de priorité ni de tri de chaînes dans la
  bibliothèque.
- Passer une fonction nommée en argument fait planter le compilateur
  (`AssertionError: unresolved var`).
- En `f64`, `--cc gcc` et `--cc clang` ne donnent pas le même résultat :
  clang fusionne multiplication et addition, gcc non. La réponse `ncorps_petit`
  diffère pour cette raison (Rust ne fusionne pas non plus, C si).

## Après la première mesure

Le tableau et la liste ci-dessus sont ceux de la première mesure. Depuis :

| programme | avant (ZC) | après (ZC gcc / clang) | C (meilleur) | Rust |
|---|---|---|---|---|
| chaines_petit | 191 | 101 / 103 | 204 | 54 |
| chaines_grand | 1146 | 743 / 735 | 987 | 369 |

- La bibliothèque a un tri pour n'importe quel type, `sort_by`, dans `std/sort`,
  et une comparaison de chaînes, `str_less`, dans `std/string`. `chaines.zc`
  les utilise à la place de son tri par fusion. ZC passe devant C, mais reste
  à environ 2 fois Rust : le comparateur est appelé par un pointeur de fonction
  au lieu d'être recopié dans le tri.

### Petits blocs, à procédé égal

`allocs_grand` varie beaucoup d'un passage à l'autre sur cette VM : les chiffres
ci-dessous sont des médianes de 15, mesurées un autre jour de charge que le
premier tableau.

| version | petit | grand |
|---|---|---|
| C gcc, liste de blocs libres par pointeurs | 107 | 346 |
| C gcc, la même par indices, comme ZC doit l'écrire | 113 | 383 |
| ZC gcc | 124 | 459 |
| C clang, indices | 139 | 463 |
| ZC clang | 160 | 548 |

Contre le même code en C, ZC perd 10 à 20 %. Enlever à la main les contrôles de
bornes du C généré rend environ la moitié de l'écart en grand avec clang (504).
Les indices viennent des données, le compilateur ne peut pas les prouver, donc
les contrôles restent. Pas de correction pour l'instant.

### Ce qui reste face à Rust sur les chaînes

Rust recopie le comparateur dans son tri. Une passe qui faisait pareil dans ZC a
été essayée puis retirée : elle supprime bien les appels par pointeur, mais avec
le C que ZC génère aujourd'hui le temps ne bouge pas. Le gain (environ 100 ms
sur 3 millions de chaînes) n'apparaît qu'avec un comparateur écrit à la main en
C, sans les contrôles des deux tranches `text[a..b]`. Il faudrait d'abord
alléger ces tranches, puis reprendre la passe.

## Découpes `a[x..x+n]`

La plupart des découpes étaient déjà prouvées sûres et sans contrôle. Quand les
bornes viennent des données, il restait une addition contrôlée et deux
comparaisons ; `a[x..x+n]` sur des entiers de 64 bits n'a plus qu'un test, qui
passe exactement dans les mêmes cas (`tests/test_subslice_span.py`).

Nouvelle mesure des deux programmes de texte, après fusion de `main` :

| programme | C gcc | C clang | Rust | ZC gcc | ZC clang |
|---|---|---|---|---|---|
| chaines_petit | 208 | 205 | 54 | 96 | 99 |
| chaines_grand | 1014 | 971 | 338 | 674 | 652 |
| mots_petit | 194 | 197 | 218 | 274 | 256 |
| mots_grand | 1026 | 1030 | 2336 | 1161 | 1108 |

Un autre fil a depuis écrit `std/strsort` (pas encore dans cette branche) et
mesure 274 ms sur 3 millions de chaînes. C'est un autre algorithme (tri à trois
voies sur des morceaux de 7 octets gardés à côté) avec un mot de mémoire de plus
par chaîne : ce n'est pas la même comparaison avec C et Rust que ci-dessus.
