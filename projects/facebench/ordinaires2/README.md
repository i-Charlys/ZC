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
| formes_petit | 54 | 104 | 113 | 98 | 895 | 51 |
| formes_grand | 227 | 239 | 239 | 239 | 931 | 239 |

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
| formes avec `--cc gcc` | 17 fois en petit, 4 en grand | C | le C généré pour une `enum` à données est mal compilé par gcc (clang, le défaut, va bien) |
| arbre_grand | 3,3 fois | Rust | pas d'ensemble ordonné dans la bibliothèque ZC ; Rust a `BTreeSet`, un autre arbre |
| csv | 1,8 à 2 fois | C, même lecteur | pas encore cherchée |
| arbre_petit | 1,8 fois Rust, 1,55 fois C à procédé égal | | récursion avec budget de profondeur, index au lieu de pointeurs |
| interp_petit | 1,31 fois | C | pas encore cherchée |
| lz | 1,2 à 1,4 fois | Rust et C | pas encore cherchée |
| creuses_petit | 1,26 fois | C | pas encore cherchée (confirmé avec dix fois plus de tours) |

## Ce que ZC a refusé ou mal compilé

- `while pc < code.len` refusé (E5001) alors que `pc` avance à chaque tour.
- La récursion sur des index de nœuds est refusée (E5001) : les sept fonctions
  de l'arbre ont dû recevoir un budget de profondeur.
- Une boucle qui construit des valeurs d'`enum` à données doit avoir une borne
  constante : `for i in 0..all.len` est refusé, `0..min(all.len, 2000000)` passe.
- `[0u8; 512 * 12]` refusé : la taille d'un tableau doit être écrite en un seul
  nombre.
- Pas de lecteur de nombres à virgule, pas d'ensemble ordonné.
- `--cc gcc` sur une `enum` à données : voir ci-dessus.
