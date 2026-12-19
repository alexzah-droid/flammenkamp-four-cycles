#!/usr/bin/env bash
# Run in Bash. The full mode recomputes all 119 text logs.
set -euo pipefail
CDPATH= cd -- "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
case "${1:---quick}" in
  --quick) limit=10; out=build/quick ;;
  --full) limit=24; out=build/full ;;
  *) echo "Use --quick or --full" >&2; exit 2 ;;
esac
mkdir -p "$out"
python3 code/check.py
cxx=${CXX:-c++}
flags=(-std=c++17 -O3 -Wall -Wextra)
# Some compiler targets do not support native CPU tuning.
if "$cxx" -march=native -x c++ -c -o /dev/null - </dev/null 2>/dev/null; then
  flags+=(-march=native)
fi
for src in shapes cover tight mixed edge margins layouts dual dual_cover centered engine tri_margins tri_projection tri_cover ambiguity rigid axis_certificates pooled_check outer; do
  "$cxx" "${flags[@]}" "code/$src.cpp" -o "build/$src"
done
"$cxx" "${flags[@]}" -DFORCE_SCALAR code/engine.cpp -o build/engine_scalar
for ((n=2; n<=limit; n+=2)); do
  for family in area similar; do
    echo "Boundary search at n=$n, $family"
    python3 code/sweep.py "$n" "$family" build/shapes > "$out/$family-$n.txt"
    diff -u "results/$family-$n.txt" "$out/$family-$n.txt"
  done
  if (( n<=22 )); then
    echo "Independent exact cover at n=$n"
    build/cover "$n" > "$out/cover-$n.txt"
    diff -u "results/cover-$n.txt" "$out/cover-$n.txt"
  fi
done
echo "Two-area shape counts and geometric searches"
if (( limit==24 )); then maxdual=24; else maxdual=10; fi
for ((n=4; n<=maxdual; n+=2)); do
  echo "Two areas, n=$n"
  build/margins "$n" > "$out/margins-$n.txt"
  diff -u "results/margins-$n.txt" "$out/margins-$n.txt"
  if (( n<=18 )); then
    build/layouts "$n" > "$out/layouts-$n.txt"
    diff -u "results/layouts-$n.txt" "$out/layouts-$n.txt"
  fi
  if (( n<=16 )); then
    build/dual_cover "$n" > "$out/dual-cover-$n.txt"
    diff -u "results/dual-cover-$n.txt" "$out/dual-cover-$n.txt"
  fi
  if (( n<=24 )); then
    if (( n==24 )); then search=build/engine; else search=build/dual; fi
    python3 code/run_dual.py "$n" "$out/margins-$n.txt" "$search" "build/jobs-$n" "${WORKERS:-2}" > "$out/dual-$n.txt"
    diff -u "results/dual-$n.txt" "$out/dual-$n.txt"
  fi
done
echo "Three-area profiles and searches"
if (( limit==24 )); then maxt=22; else maxt=10; fi
for ((n=6; n<=maxt; n+=2)); do
  echo "Dependent ratios at n=$n"
  build/tri_margins "$n" > "$out/tri-margins-$n.txt"
  diff -u "results/tri-margins-$n.txt" "$out/tri-margins-$n.txt"
  python3 code/run_tri.py "$n" "$out/tri-margins-$n.txt" build/engine "build/triple-jobs-$n" "${WORKERS:-2}" > "$out/tri-$n.txt"
  diff -u "results/tri-$n.txt" "$out/tri-$n.txt"
  if ((n<=16)); then
    python3 code/run_tri.py "$n" "$out/tri-margins-$n.txt" build/engine_scalar "build/scalar-jobs-$n" "${WORKERS:-2}" > "build/scalar-$n.txt"
    diff -u "$out/tri-$n.txt" "build/scalar-$n.txt"
  fi
  if ((n<=14)); then
    python3 code/cover_inputs.py "$n" | build/tri_cover "$n" > "$out/tri-cover-$n.txt"
    diff -u "results/tri-cover-$n.txt" "$out/tri-cover-$n.txt"
  fi
  if ((n==10 || n==22)); then
    build/tri_projection "$n" > "$out/projection-$n.txt"
    diff -u "results/projection-$n.txt" "$out/projection-$n.txt"
  fi
done
if (( limit==24 )); then
  python3 code/area_graphs.py 22 > "$out/graphs-22.txt"
  python3 code/area_graphs.py 22 "$out/graphs-22.txt" | build/ambiguity 22 > "$out/ambiguity-22.txt"
  build/axis_certificates < "$out/projection-22.txt" > "$out/certificates-22.txt"
  python3 code/rigid_inputs.py "$out" | build/rigid > "$out/rigid-22.txt"
  python3 code/rigid_inputs.py "$out" geometry | build/engine 22 3 > "$out/rigid-geo-22.txt"
  python3 code/high_rank.py "$out/graphs-22.txt" | build/engine 22 3 > "$out/high-rank-22.txt"
  python3 code/shared.py "$out/graphs-22.txt" build/engine build/shared-jobs "${WORKERS:-2}" > "$out/shared-22.txt"
  python3 code/frontier.py "$out" > "$out/frontier-22.txt"
  diff -u results/frontier-22.txt "$out/frontier-22.txt"
  batch=$(mktemp -d build/batch.XXXXXX)
  for rank in 2 1; do
    python3 code/search_frontier.py . build/engine "$batch/rank$rank" "$rank" "${WORKERS:-2}" > "$out/rank$rank-22.txt"
    diff -u "results/rank$rank-22.txt" "$out/rank$rank-22.txt"
  done
  python3 code/pooled.py "$out" > "$out/pooled-22.txt"
  python3 code/same_totals.py "$out" | build/ambiguity 22 > "$out/same-totals-22.txt"
  python3 code/small_cover.py "$out" | build/tri_cover 22 > "$out/cyclic-cover-22.txt"
  python3 code/outer.py build/outer "$batch/outer" "${WORKERS:-2}" > "$out/outer-22.txt"
  python3 code/outer_audit.py | build/tri_cover 22 > "$out/outer-cover-22.txt"
  python3 code/audit_frontier.py "$out" forest > "$out/forest-22.txt"
  python3 code/run_centered.py 41 build/centered > "$out/centered.txt"
  diff -u results/centered.txt "$out/centered.txt"
else
  python3 code/run_centered.py 15 build/centered > "$out/centered.txt"
  awk '$1<=15' results/centered.txt | diff -u - "$out/centered.txt"
fi
cut -d' ' -f1-3 results/pooled-22.txt | build/pooled_check > build/pooled-check.txt
diff -u results/pooled-22.txt build/pooled-check.txt
python3 code/rigid_inputs.py results geometry | build/engine_scalar 22 3 > build/rigid-scalar.txt
diff -u results/rigid-geo-22.txt build/rigid-scalar.txt
python3 code/run_exception.py build/dual > "$out/exception-24.txt"
diff -u results/exception-24.txt "$out/exception-24.txt"
python3 code/run_exception.py build/engine > build/engine-exception-24.txt
diff -u results/exception-24.txt build/engine-exception-24.txt
python3 code/profiles.py > "$out/profiles.txt"
diff -u results/profiles.txt "$out/profiles.txt"
python3 code/band.py 30 build/edge > "$out/edge.txt"
diff -u results/edge.txt "$out/edge.txt"
echo "Testing the minimum area bound"
for ((m=1; m<=15; m++)); do build/mixed "$m"; done > "$out/mixed.txt"
diff -u results/mixed.txt "$out/mixed.txt"
if (( limit==24 )); then
  echo "Testing fixed matchings through m=30"
  python3 code/run_tight.py 30 build/tight > "$out/tight.txt"
  python3 code/check.py "$out"
  python3 code/recover.py "$out"
  diff -ru results "$out"
  echo "All logs reproduced."
else
  python3 code/run_tight.py 12 build/tight > "$out/tight.txt"
  awk '$1=="solution" || $1<=12' results/tight.txt | diff -u - "$out/tight.txt"
  echo "Quick comparison passed. Use --full for every search."
fi
