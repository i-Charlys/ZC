#!/bin/sh
# Construit, verifie contre un tableau temoin, puis mesure (x86-64 avec AVX2).
set -e
cd "$(dirname "$0")"
out=$(mktemp -d)
CF="-O3 -mavx2 -mpopcnt -fno-strict-aliasing"
gcc $CF -o "$out/banc" banc.c
gcc $CF -DPLANS -o "$out/banc_pp" banc.c
gcc $CF -DPLANS -o "$out/annexes" annexes.c -lpthread
"$out/banc" controle 200
"$out/banc_pp" controle 200
"$out/annexes"
res="$out/resultats.csv"
echo "rangement,cas,pages,lignes,ram_mo,tables_pages_mo,charge_ns,somme_ms,somme_verif_ms,filtre_ms,maj_chaque_ms,maj_tout_ms,lecture_ns,ecriture_ns,somme,compte,somme_apres,compte_apres,somme_verif,acc" > "$res"
for c in constant petit base negatif moyen rare1m rare10k rare100 grand; do
  for r in plat64 plat8 etages blocs pages; do
    if [ $r = plat8 ] && [ $c != petit ]; then continue; fi
    if [ $r = pages ]; then "$out/banc_pp" blocs $c 27 | sed "s/^blocs/pages/" >> "$res"
    else "$out/banc" $r $c 27 >> "$res"; fi
  done
done
echo "$res"
