# `--vulkan` en automatique : ce qui est mesuré et ce qui ne l'est pas

État au commit `bf3a8f9`, le 2 janvier 2027. Les réglages de `csrc/zc_split.h` s'arrêtent là : sans mauvaise période à mesurer, un nouveau changement se ferait à l'aveugle.

Machine : i7-12700K et Intel Arc A380, Fedora. La référence est le même programme en `par for`.

## Mesuré sur la carte

Trois passes en 21 minutes, toutes en bonne période. Médianes, un chiffre négatif veut dire plus rapide.

| Boucle | 45 appels | 200 appels | 1000 appels |
| :--- | :--- | :--- | :--- |
| Toutes les paires (16384 x 16384) | -18 à -21 % | -45 à -46 % | -54 % |
| Banc sans boucle intérieure | +2 % (pire +8 %) | +4 % (pire +6 %) | non mesuré |

- Sur 150 lancements de la première boucle, 2 finissent sans la carte. Aucun ne dépasse de plus de 6 % la médiane de `par for`.
- Les résultats de la carte sont les mêmes que ceux du processeur (empreintes vérifiées).
- Le banc à 200 appels est à la limite haute du critère (3 à 5 % de perte au plus).

## Pas prouvé

- **Les mauvaises périodes.** Par moments la carte ne démarre pas pour de bon et sa cause est inconnue. La dernière a été mesurée sur les versions précédentes (`933f772` et `8feca06`) : +6 à +7 % à 45 appels (pire +25 %), +3 % à 200, +1 % à 1000. À 45 appels, c'est au-dessus du critère.
- **`bf3a8f9` en mauvaise période.** Il garde la série ouverte jusqu'à l'essai des deux côtés, et saute la carte seule si un quart des lignes dépasse déjà le processeur. Aucune des deux règles n'est vérifiée sur la carte. La seconde ne s'est jamais déclenchée dans 20 lancements tracés.
- **Le départ des deux côtés à un huitième** (`933f772`) n'a jamais servi sur la carte.
- En simulation (`csrc/test_split.c`), une carte 7 fois lente coûte 99 % du temps processeur à 45 appels. Une carte qui met 6,7 ms à démarrer chaque envoi en coûte 107 %, contre 104 % avant `bf3a8f9`. On ne sait pas laquelle ressemble à la vraie.
- Le M1 n'a pas été mesuré sur ce commit.
- Seules ces deux boucles ont été mesurées sur ce commit.

Dans les 3 lancements sans la carte (en bonne période, non tracés), elle consommait 18,6 W, contre 18,1 au repos et 33 à 34 au travail, et dormait 67 à 93 % du temps, sans limitation signalée.

## Garder une trace si une mauvaise période revient

Depuis la racine du dépôt :

```sh
bin/zc benchmarks/vulkan_toutes_paires.zc -o /tmp/tp --vulkan
mkdir -p traces
for i in $(seq 100); do
  ZC_VK_TRACE=late /tmp/tp > /dev/null 2> /tmp/trace.txt
  grep 'auto split' /tmp/trace.txt | tail -1 | grep -q 'kept cpu' && cp /tmp/trace.txt "traces/$(date +%H%M%S)-$i.txt"
done
ls traces
```

Chaque fichier gardé est un lancement de 200 appels qui a fini sans la carte. `ZC_VK_TRACE=late` n'écrit qu'à la fin du programme, pour ne pas perturber la mesure.
