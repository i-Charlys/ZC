# Deuxième série de six programmes ordinaires

Liste, tailles et règles fixées avant toute mesure. Les règles sont celles de
la première série (`../ordinaires/README.md`).

| nom | ce que fait le programme | petite taille | grande taille |
|---|---|---|---|
| `interp` | interpréteur d'une petite machine à registres : dix sortes d'instructions, programme tiré au hasard | 64 instructions, 2 M de tours | 100 000 instructions, 1 000 tours |
| `creuses` | produit de deux matrices creuses (lignes compressées, accumulateur dense), en `f64` | 2 000 lignes, 10 valeurs par ligne, 500 fois (50 au départ, trop court) | 100 000 lignes, 20 valeurs par ligne |
| `arbre` | ensemble ordonné : ajouter la clé si elle manque, la retirer sinon | 1 000 clés, 3 M d'opérations | 1 M de clés, 3 M d'opérations |
| `csv` | lire un CSV en mémoire (texte, nombres à virgule, entiers) et additionner par catégorie | 100 000 lignes, 10 fois | 3 M de lignes |
| `lz` | compresser (LZ77 à table de hachage), décompresser, vérifier | 64 Ko, 300 fois | 64 Mo |
| `formes` | faire avancer des objets de quatre sortes différentes, qui rebondissent | 1 000 objets, 20 000 pas | 2 M d'objets, 10 pas |

En plus des temps, noter tout programme que ZC refuse, compile mal, ou oblige à
écrire autrement.

## Résultats

Même VM et mêmes compilateurs que la première série. Temps en ms, médiane de 5,
les six versions donnent les mêmes réponses. Pour relancer :
`ZC=../../../bin/zc ./run.sh`.

| programme | C gcc | C clang | Rust | Rust vérifié | ZC gcc | ZC clang |
|---|---|---|---|---|---|---|
| interp_petit | 165 | 182 | 168 | 167 | 240 | 216 |
| interp_grand | 878 | 853 | 900 | 895 | 946 | 890 |
| creuses_petit | 293 | 281 | 555 | 536 | 400 | 354 |
| creuses_grand | 505 | 501 | 595 | 598 | 518 | 528 |
| arbre_petit | 312 | 391 | 250 | 248 | 474 | 440 |
| arbre_grand | 2841 | 3490 | 768 | 762 | 2564 | 3080 |
| csv_petit | 73 | 73 | 44 | 42 | 25 | 18 |
| csv_grand | 224 | 224 | 131 | 126 | 86 | 60 |
| lz_petit | 68 | 66 | 61 | 57 | 82 | 86 |
| lz_grand | 267 | 271 | 259 | 256 | 329 | 358 |
| formes_petit | 54 | 104 | 112 | 98 | 53 | 50 |
| formes_grand | 217 | 230 | 233 | 233 | 228 | 231 |

Deux lignes trompent si on s'arrête au tableau :

- `csv` : ZC n'a pas de lecteur de nombres à virgule, `csv.zc` en écrit un à la
  main, bien plus léger que `strtod` ou `parse`. Le même lecteur écrit en C fait
  9 ms en petit et 34 en grand (gcc). **ZC est donc environ 2 fois plus lent.**
- `arbre` : le C alloue chaque nœud avec `malloc`. Avec un tableau de nœuds et
  une liste des libres, comme ZC doit le faire, C gcc fait 284 ms en petit et
  environ 3 000 en grand.

## Toutes les pertes

| programme | écart | contre | cause |
|---|---|---|---|
| arbre_grand | 3,3 fois | Rust | pas d'ensemble ordonné dans la bibliothèque ZC ; Rust a `BTreeSet`, un autre arbre |
| csv | 1,8 à 2 fois | C, même lecteur | pas encore cherchée |
| arbre_petit | 1,8 fois Rust, 1,55 fois C à procédé égal | | récursion avec budget de profondeur, index au lieu de pointeurs |
| interp_petit | 1,31 fois | C | pas encore cherchée |
| lz | 1,2 à 1,4 fois | Rust et C | pas encore cherchée |
| creuses_petit | 1,26 fois | C | le compilateur C ignore que les tranches ne se recouvrent pas, voir plus bas |

## Ce que ZC a refusé ou mal compilé

- `while pc < code.len` refusé (E5001) alors que `pc` avance à chaque tour.
- La récursion sur des index de nœuds est refusée (E5001) : les sept fonctions
  de l'arbre ont dû recevoir un budget de profondeur.
- Une boucle qui construit des valeurs d'`enum` à données doit avoir une borne
  constante : `for i in 0..all.len` est refusé, `0..min(all.len, 2000000)` passe.
- `[0u8; 512 * 12]` refusé : la taille d'un tableau doit être écrite en un seul
  nombre.
- Pas de lecteur de nombres à virgule, pas d'ensemble ordonné.
- `--cc gcc` sur une `enum` à données était 17 fois plus lent que C (895 ms en
  petit, 931 en grand) : corrigé, voir ci-dessous. `formes` est remesuré dans le
  tableau.

## Corrigé : `enum` à données avec gcc

Deux causes, toutes deux dans le C généré (clang n'était pas touché) :

- la charge utile était une `union` : gcc ne la découpe pas en champs, écrit
  chaque valeur seule puis relit le tout en bloc. Quand toutes les variantes ont
  le même type à chaque position, ZC émet maintenant une `struct`, de même
  taille et aux mêmes décalages ;
- un élément de tableau qui contient une telle `enum` était copié par `memcpy` :
  il l'est maintenant par une affectation qui accepte tout alignement et tout
  alias (`ZC_RT_LOAD`, `ZC_RT_STORE`). Les autres structures gardent `memcpy`,
  plus rapide pour elles sous gcc (`interp` passait de 240 à 306 ms sinon).

Une `enum` dont deux variantes mettent des types différents à la même position
garde sa `union`, et reste probablement lente avec gcc : pas mesuré.

## D'où vient l'écart de `creuses_petit`

Mesures à part, médiane de 7, sur des C retouchés à la main.

| version | gcc | clang |
|---|---|---|
| C d'origine, un `malloc` par tableau | 298 | 282 |
| même C, mêmes blocs, mais le compilateur ne sait plus qu'ils sont distincts | 354 | 346 |
| tous les tableaux dans une seule zone (`creuses_arene.c`) | 350 | 346 |
| la même zone, chaque bloc déclaré distinct | 300 | 284 |
| ZC | 404 | 355 |
| ZC, noyau à paramètres `restrict` | 406 | 357 |
| ZC, contrôles d'index retirés | 378 | 338 |
| ZC, les deux à la fois | 315 | 290 |

- La cause n'est pas le rangement en mémoire (ni l'alignement, ni les pages, ni
  les adresses proches modulo 4 Ko) : c'est ce que le compilateur C sait des
  recouvrements. `malloc` le lui dit gratuitement en C ; les tranches de ZC ne
  le lui disent pas, bien que le chemin rapide les teste déjà.
- `restrict` sur des variables locales ne sert à rien ici : il faut des
  paramètres de fonction, et qu'aucun contrôle ne reste dans la boucle.
- Pour le rendre à ZC : sortir le chemin rapide dans une fonction à paramètres
  `restrict`, suivre le maximum des index de colonne, et sortir de la boucle les
  contrôles du curseur de sortie.
- Essayé ensuite dans le compilateur, avec les tests qu'il faut pour retirer ces
  contrôles sans danger : 396 à 409 ms avec gcc, 359 à 343 avec clang, et
  `restrict` n'apporte rien. Le 315 / 290 ci-dessus retirait des contrôles sans
  rien tester : ce n'est pas un gain atteignable tel quel. Non retenu.

## Sur la branche commune

Les deux séries relancées avec le compilateur de `claude/project-thread-c0dht7`
à 9e6b3eb, puis chaque programme ZC alterné 7 fois contre celui de cette
branche. Pas de gêne entre les gains : tout est à moins de 6 % (ou 5 ms), sauf

- `formes` avec gcc (894 et 930 ms contre 54 et 231) : la correction b327750
  n'y est pas encore ;
- `mots_petit` (286 contre 271 avec gcc, 285 contre 253 avec clang) : la
  branche commune n'a pas encore 185f3c6, le contrôle unique des découpes.
  En l'ajoutant seul à la branche commune, on retombe à 260 et 253.

La réponse de `ncorps_petit` diffère toujours entre les versions qui fusionnent
multiplication et addition et les autres, comme noté dans la première série.
