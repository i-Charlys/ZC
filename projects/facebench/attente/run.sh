#!/bin/sh
# Builds the programs that wait in C, Rust and ZC and times them from launch.
# ZC=path/to/zc ./run.sh [program...]
set -e
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
ZC=${ZC:-zc}
OUT=${OUT:-/tmp/zc-attente}
PROGRAMS=${*:-salut petits cherche requete chaine serveur}
mkdir -p "$OUT"
[ -f "$OUT/data/questions.txt" ] || python3 gen.py "$OUT/data"
D=$(cd "$OUT/data" && pwd)
gcc -O2 mesure.c -o "$OUT/mesure"
for p in $PROGRAMS; do
    gcc -O3 -march=native "$p.c" -o "$OUT/$p.c_gcc"
    clang -O3 -march=native "$p.c" -o "$OUT/$p.c_clang" 2>/dev/null
    rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C codegen-units=1 "$p.rs" -o "$OUT/$p.rust"
    "$ZC" "$p.zc" --march native --cc gcc -o "$OUT/$p.zc_gcc" >/dev/null
    "$ZC" "$p.zc" --march native --cc clang -o "$OUT/$p.zc_clang" >/dev/null
done
M="$OUT/mesure"
head -1 "$D/questions.txt" > "$OUT/q1.txt"
for p in $PROGRAMS; do
    # three rounds, the versions alternated
    for round in 1 2 3; do
        for n in c_gcc c_clang rust zc_gcc zc_clang; do
            x="$OUT/$p.$n"
            case $p in
                salut) echo "salut $n $($M fois 200 "$x")" ;;
                petits) echo "petits $n $($M fois 10 "$x" "$D/petits.list")" ;;
                cherche) echo "cherche $n $($M fois 5 "$x" "$D/gros.list" aiguille)" ;;
                requete) echo "requete $n $($M fois 30 "$x" "$D/table.csv" c07)" ;;
                chaine) for s in lente rapide; do
                        echo "chaine_$s $n $($M fois 3 sh -c "'$x' $s | '$x' filtre | '$x' somme")"
                    done ;;
                serveur) echo "serveur $n $($M serveur "$D/questions.txt" "$x" "$D/cles.txt")"
                    # one start is one sample: time ten more, with one question each
                    for i in 1 2 3 4 5 6 7 8 9 10; do
                        echo "serveur_depart $n $($M serveur "$OUT/q1.txt" "$x" "$D/cles.txt")"
                    done ;;
            esac
        done
    done
done
