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
