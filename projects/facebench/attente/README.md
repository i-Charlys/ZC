# Troisième série : des programmes qui attendent

Liste et règles fixées avant d'écrire les programmes et avant de regarder le C
que ZC en tire. Les séries précédentes mesuraient le calcul ; celle-ci mesure
**le temps jusqu'à la réponse**.

| nom | ce que fait le programme | taille |
|---|---|---|
| `salut` | affiche une ligne et s'arrête | 200 lancements |
| `petits` | lit une liste de chemins, puis chaque fichier, et affiche ses lignes et ses mots dès qu'il est lu | 2 000 fichiers de 1 à 8 Ko |
| `cherche` | cherche un mot dans de gros fichiers et affiche chaque ligne trouvée dès qu'elle l'est | 16 fichiers de 4 Mo |
| `requete` | charge une table CSV, répond à la question donnée sur la ligne de commande, s'arrête | 200 000 lignes |
| `chaine` | trois commandes reliées par des tubes : une source, un filtre, une somme qui affiche au fur et à mesure | source lente (100 envois de 20 lignes, 5 ms entre deux) ; source rapide (2 M de lignes) |
| `serveur` | petit serveur local clé-valeur en UDP ; un client pose les questions une par une | 100 000 clés, 20 000 questions |

## Règles

- C et Rust simples et équivalents ; les trois versions donnent les mêmes
  réponses.
- Chaque ligne de réponse part dès qu'elle est produite (comme dans un
  terminal).
- On mesure, depuis le lancement, le temps jusqu'au premier octet de réponse et
  le temps total ; pour le serveur, la première réponse puis le temps de chaque
  question (médiane et 99e centile).
- Toutes les pertes sont publiées, ainsi que ce que ZC refuse, compile mal ou
  oblige à écrire autrement.

## Résultats

Même VM et mêmes compilateurs que les séries précédentes. Médiane de trois
séries alternées ; les cinq versions donnent les mêmes réponses. Pour relancer :
`ZC=../../../bin/zc ./run.sh`.

Temps jusqu'au premier octet de réponse puis temps total, en ms.

| programme | C gcc | C clang | Rust | ZC gcc | ZC clang |
|---|---|---|---|---|---|
| salut | 0,73 / 0,76 | 0,74 / 0,77 | 0,92 / 0,96 | 0,76 / 0,79 | 0,75 / 0,78 |
| petits | 0,96 / 30,6 | 0,93 / 24,8 | 1,18 / 39,1 | 0,98 / 43,4 | 0,99 / 30,2 |
| cherche | 1,17 / 40 | 1,17 / 41 | 1,67 / 89 | 1,35 / 83 | 1,40 / 87 |
| requete | 4,6 / 4,7 | 4,6 / 4,6 | 5,4 / 5,5 | 3,2 / 3,2 | 3,2 / 3,3 |
| chaine, source lente | 2,0 / 512 | 2,4 / 513 | 2,3 / 512 | 2,2 / 511 | 2,0 / 511 |
| chaine, source rapide | 2,0 / 438 | 2,0 / 443 | 2,2 / 811 | 2,0 / 383 | 2,0 / 373 |
| serveur, première réponse | 13,6 | 13,2 | 7,1 | 6,9 | 7,0 |

La première réponse du serveur est la médiane de 30 lancements. Serveur, par question : 24,4 µs en médiane et 41 µs au 99e centile pour C et
Rust, 24,7 et 41 pour ZC.

## Corrigé : la dernière commande d'un tube répondait à la fin

Première mesure, avant correction : avec la source lente, ZC donnait sa première
réponse après **510 ms contre 2 ms** en C et en Rust, et 14 ms contre 2 avec la
source rapide. `stdin_read` appelle `fread`, qui attend que le tampon soit plein
ou que l'entrée se ferme. Il garde ce sens, pour les programmes qui lisent tout
en un appel. Deux ajouts pour ceux qui répondent au fil de l'eau :

- `stdin_read_some`, dans `std/io`, rend ce qui est arrivé, comme `read` ;
- `line_reader` et `stdin_next_line`, dans `std/lines`, donnent chaque ligne
  dès qu'elle est entière. `chaine.zc` les utilise.

`tests/test_stdin_pipe.py` le vérifie derrière un tube lent. Sous Windows,
`stdin_read_some` attend comme `stdin_read`.

## Pertes

Meilleur ZC contre le meilleur des autres.

| programme | écart | contre | cause |
|---|---|---|---|
| cherche, total | 2 fois | C | le programme cherche les fins de ligne octet par octet. En les cherchant avec `bytes_find`, ZC met 56 ms : 1,4 fois. La bibliothèque n'a pas de recherche de sous-chaîne |
| petits, total | 1,22 fois (1,4 avec gcc contre gcc) | C clang | pas encore cherchée ; chaque fichier est ouvert par `mmap` puis recopié |
| cherche, première réponse | 1,15 fois | C | le fichier entier est projeté avant de chercher |

`requete` et `chaine` à source rapide sont plus rapides en ZC ; `salut` et la
première réponse du serveur sont à égalité. Une première mesure donnait le
serveur à 1,12 fois Rust : chaque série ne comptait qu'un lancement, et l'écart
disparaît sur 30. `run.sh` en fait maintenant 30.

## Ce que ZC n'a pas, ou oblige à écrire autrement

- Pas de pause (`sleep`) : `usleep` déclaré à la main.
- Pas de recherche de sous-chaîne.
- `std/net` ne fait que de l'UDP local et ne donne pas l'adresse de l'émetteur :
  la question doit porter son port, dans les trois versions. Pas de TCP.
- Pas de liste des fichiers d'un dossier : les programmes lisent une liste de
  chemins.
- `lines(...)?` qui rend une valeur ne peut pas finir une branche de `if` à côté
  de branches sans valeur (E2001) : il faut `_r := lines(...)?`.
- `print_i64` ne vide pas le tampon de sortie : une réponse écrite avec lui
  attend la fin du programme quand la sortie est un tube.
