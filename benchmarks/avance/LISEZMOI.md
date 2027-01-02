# L'attente vue par le programme : `ahead`

Question oui/non sur un fichier d'1 Go (« au moins S octets ≤ 76 ? »), puis un
travail qui dépend de la réponse (hachage de 256 Mio, environ 0,29 s). Un
échantillon de 256 unités de 4 Kio donne un `Probable`, la lecture de tout le
fichier donne l'`Exact`. Le fichier est retiré de la mémoire avant chaque essai,
donc l'exact attend le disque.

`ZC=../../bin/zc python3 mesure.py 5`. Machine : conteneur à 4 cœurs Intel Xeon,
disque virtuel. Médiane de 5 essais, en millisecondes depuis le début : réponse
exacte / résultat final (attente après la réponse exacte).

| cas | l'un après l'autre | avec `ahead` |
|---|---|---|
| prédiction juste, oui | 493 / 779 (286) | 496 / 496 (0) |
| prédiction juste, non | 501 / 787 (286) | 511 / 511 (0) |
| prédiction fausse | 504 / 789 (284) | 511 / 797 (286) |

Le résultat est le même des deux façons (vérifié par `mesure.py`).

- Prédiction juste : le travail est caché derrière la lecture, l'attente après
  la réponse exacte disparaît.
- Prédiction fausse : le travail est refait avec la bonne réponse. Le temps est
  celui du programme l'un après l'autre, à quelques millisecondes près.

## Limites

- Une seule décision oui/non à la fois.
- Il faut un deuxième cœur, ou une décision qui attend un disque : deux calculs
  sur un seul cœur ne gagnent rien.
- Le travail lancé pour rien n'est pas arrêté : s'il est plus long que la
  décision et le travail qui le remplace, on l'attend avant de rendre la main.
