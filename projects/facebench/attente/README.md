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
