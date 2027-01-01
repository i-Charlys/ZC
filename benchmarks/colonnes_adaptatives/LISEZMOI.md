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
Une colonne `i64` passe en blocs quand la table n'est que remplie (`spawn`), comptee et
parcourue par `for`, sans vue, invariant, `par`, `#[task]`, `zc_reload` ni
`run_until_idle`, avec au moins 65536 lignes, et qu'aucune boucle dessus ne se calculerait
une fois par situation. Sinon elle reste en `i64`. `--dump-columns` dit pourquoi,
`--no-block-columns` coupe tout. La boucle compilee prend 512 lignes a la fois, choisit la
largeur une fois, travaille sur des i64, puis range avec un test pour le paquet. Un corps
avec appel, boucle, `break` ou `return` passe ligne par ligne.

### Un seul controle de depassement par paquet

La fenetre du bloc (minimum, minimum + largeur) repond souvent sans lire les lignes
(`zclang/block_loops.py`) :

* `s += e.x`, `s -= e.x * e.y`, ... : un test pour 512 lignes, puis une boucle sans
  controle ; s'il ne passe pas, la boucle ecrite, qui s'arrete a la meme ligne ;
* `if e.x > k { ... }` : un paquet ou rien ne passe est saute ; si le corps ne fait
  qu'accumuler, les lignes sont comptees ou additionnees sans controle ;
* `e.x += k` : un bloc entier touche et qui ne peut pas deborder ne change que sa base.

`tests/test_block_loops.py` tire des programmes au hasard, avec des sommes posees pile a
la limite de `i64` et un cran apres, et compare a un modele Python et a
`--no-block-columns` (meme sortie, meme message d'arret).

2^24 lignes, une passe, meilleur de 3 lancements (gcc 13.3, un coeur, machine virtuelle).
Petites : 0..199. Grandes : au hasard sur 0..2^38 (8 octets). Limite : alternance de
+2^62 et -2^62, ou le test de somme echoue a chaque paquet.

| ms par passe | `i64` | blocs avant | blocs |
|---|---|---|---|
| petites, somme | 19 | 10 | 0,7 |
| petites, filtre | 20 | 17 | 0,8 |
| petites, `+= 1` | 13,6 | 13 | 0,02 |
| grandes, somme | 20 | 17 | 9 |
| grandes, filtre | 18 | 22 | 11 |
| grandes, `+= 1` | 13 | 21 | 21 |
| limite, somme | 19 | 17 | 18 |
| limite, filtre | 13 | 16 | 9 |
| limite, `+= 1` | 13 | 21 | 21 |

Les blocs de 8 octets ne peuvent pas changer de base : `+= 1` y reste plus lent qu'un
tableau `i64` simple, comme avant. La seule perte ajoutee est la somme du cas limite
(un balayage pour rien).

## Deja vu ailleurs
ZC avait deja `ZcFor64Array` (`zc_ultra_mem.h`) : base + ecarts en bits par blocs de 64,
construit une fois, sans ecriture.
Plans d'octets avec arret anticipe : ByteSlice (SIGMOD 2015). Base + ecarts par bloc :
technique classique de compression de colonnes. Je n'ai pas trouve la combinaison avec
des pages jamais ecrites et des plans de pages, apres une recherche rapide seulement.
