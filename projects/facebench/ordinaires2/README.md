# Deuxième série de six programmes ordinaires

Liste, tailles et règles fixées avant toute mesure. Les règles sont celles de
la première série (`../ordinaires/README.md`).

| nom | ce que fait le programme | petite taille | grande taille |
|---|---|---|---|
| `interp` | interpréteur d'une petite machine à registres : dix sortes d'instructions, programme tiré au hasard | 64 instructions, 2 M de tours | 100 000 instructions, 1 000 tours |
| `creuses` | produit de deux matrices creuses (lignes compressées, accumulateur dense), en `f64` | 2 000 lignes, 10 valeurs par ligne, 50 fois | 100 000 lignes, 20 valeurs par ligne |
| `arbre` | ensemble ordonné : ajouter la clé si elle manque, la retirer sinon | 1 000 clés, 3 M d'opérations | 1 M de clés, 3 M d'opérations |
| `csv` | lire un CSV en mémoire (texte, nombres à virgule, entiers) et additionner par catégorie | 100 000 lignes, 10 fois | 3 M de lignes |
| `lz` | compresser (LZ77 à table de hachage), décompresser, vérifier | 64 Ko, 300 fois | 64 Mo |
| `formes` | faire avancer des objets de quatre sortes différentes, qui rebondissent | 1 000 objets, 20 000 pas | 2 M d'objets, 10 pas |

En plus des temps, noter tout programme que ZC refuse, compile mal, ou oblige à
écrire autrement.
