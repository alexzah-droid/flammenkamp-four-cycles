# Area rigidity and shape restrictions for four-cycle no-three-in-line configurations

## Focused working paper · 20 December 2026

[Diagonal moments and area restrictions](paper/article.pdf) · [Checks and source](paper/README.md) · [Prior work](paper/PRIOR_ART.md)

The paper adds a bound on the area sum of any selection of rectangles and a stability criterion for a smaller central configuration. The unrestricted conjecture remains open. The longer manuscript below remains available for comparison.

## Earlier study

**active research release v3, work in progress**

The [v3 tag](https://github.com/alexzah-droid/flammenkamp-four-cycles/tree/v3) preserves the earlier release. The manuscript and search logs here are from [revision 4](https://github.com/alexzah-droid/flammenkamp-four-cycles/tree/v4), dated 19 December 2026. The draft awaits independent review.

**[Read the paper](manuscript.pdf)** · [Source](manuscript.tex) · [Lean proofs](lean/Flammenkamp) · [Case logs](results) · [Remaining area triples](results/forest-22.txt)

On an n × n grid with n = 2m, pair the rows, pair the columns and match the two sets of pairs to form m rectangles. Each rectangle gives a four-cycle when you alternate row and column moves between corners. This *layout* is a *configuration* if no three of its 4m corners are collinear. Coordinates start at zero. Heights and widths are differences of coordinates.

## Proven/verified

### Computational results

The searches count configurations up to the eight symmetries of the square. Each count below is the total across the indicated even grid sizes.

| Condition | Grid side n | Classes |
|---|---|---|
| One common area | 2 through 24 | [5](figures/classes.pdf) |
| Similar rectangles, allowing rotation | 2 through 24 | The same 5 |
| Exactly two areas | 4 through 24 | [5](figures/dual.pdf) |
| Exactly three areas, all triples | 6 through 10 | [3](code/examples.py) |
| Exactly three areas, multiplicatively dependent ratios only | 6 through 22 | 1, at n = 10 |

The last two rows overlap. The dependent case has areas 1, 4 and 8.

On **22 × 22**, the geometric searches give two necessary conditions for a configuration with exactly three areas. The largest rectangle has area at most 399, and the graph joining possible heights to widths for those areas must be a forest. Given the three areas, the row and column gap profiles then determine the ordered shape table. Pooling both profiles still determines the shapes up to individual rotations.

Sections 30–34 of the manuscript cover the integral basis for changes after pooling, ambiguous layouts and the geometric exclusions.

### Lean proofs

* [Area rigidity](lean/Flammenkamp/Rigidity.lean) proves that if every rectangle has area greater than m(m−1), each crosses both midlines and has height plus width equal to 2m.
* [Two-area uniqueness](lean/Flammenkamp/TwoAreas.lean) proves that for two fixed areas, the two gap profiles determine the multiplicities of ordered shapes.
* [Pooled.lean](lean/Flammenkamp/Pooled.lean) proves uniqueness under leaf elimination. [Outer.lean](lean/Flammenkamp/Outer.lean) classifies the possible dimensions above area 399 on side 22.

The [declaration list](#lean-proofs-by-manuscript-statement) gives the scope of the formalization. Lean does not certify the completeness of the C++ searches.

## Open / in progress

**Flammenkamp’s conjecture.** It remains open whether there are only finitely many four-cycle configurations up to square symmetry and whether Flammenkamp’s fifteen examples exhaust them.

**Three areas on 22 × 22.** The [remaining frontier](results/forest-22.txt) contains **473,586 candidate area triples**. Whether any admits a configuration remains open. No new configuration is claimed.

* The [revision 3 frontier](results/frontier-22.txt) contained 1,072 cyclic triples. The searches for the [942 rank-one triples](results/rank1-22.txt) and [130 rank-two triples](results/rank2-22.txt) recorded no solutions.
* Of the 483,698 forest triples left before the final area cutoff, the [large-rectangle search](results/outer-22.txt) excluded 5,892 with maximum area 400 and 4,220 with maximum area 420. The earlier tests had already excluded 441.

## Quick start reproduction

Run these commands from the repository root. Check the files before rebuilding anything. On macOS, `shasum -a 256 -c SHA256SUMS` is an alternative to `sha256sum`.

~~~sh
sha256sum -c SHA256SUMS
~~~

**Quick run.** Use Bash, Python 3.9 or newer with assertions enabled, and a C++17 compiler supporting GCC or Clang bit-count intrinsics. No external solvers, third-party Python packages or online data are needed for the search.

~~~sh
bash reproduce.sh --quick
~~~

This audits the supplied logs, compiles the search programs and compares selected reruns with the logs. Generated binaries and logs go under `build/`. To audit the logs alone, run `python3 code/check.py`.

**Lean build.** Use the [pinned Lean 4.37.1 toolchain](lean/lean-toolchain) with Lake. The project uses only Lean and its standard library.

~~~sh
(cd lean && lake build)
~~~

**Full reproduction.** This command regenerates all 119 text logs and compares them byte for byte with `results/`. Allow substantial CPU time.

~~~sh
bash reproduce.sh --full
~~~

## Reproduction details

### Log audit

[The Python audit](code/check.py) checks starting cases, group identifiers, parameter coverage, exact-cover candidate counts and tabulated node totals. For every reported solution, it tests all point triples by integer determinants and reduces witnesses under the eight symmetries of the square. It compares the orbits with the data for the ten one- and two-area diagrams and checks the three additional representatives against the three-area logs. It also recomputes the profile table and runs the independent checks in [identities.py](code/identities.py).

A case with no reported solutions needs a completion record. Establishing exhaustiveness also requires a trusted execution of the search. Auditing the logs alone cannot establish it.

### Search modes

Quick mode reruns the one-area, similarity, two-area and dependent three-area searches through n = 10, the original forced pairings through m = 12 and the central-square cases through m = 15. It also runs all mixed-area, exceptional, equality-case and displacement-profile tests.

In full mode, particularly expensive cases include two areas at n = 24, three areas at n = 22, similarity at n = 24 and the square case (m,r) = (29,0). The recorded environment was x86-64 macOS with Apple Clang 21.0.0 and Python 3.9.6. Set `CXX` to another compatible compiler’s executable name or path, for example `CXX=g++ bash reproduce.sh --quick`. The script uses `-march=native` when the compiler accepts it.

### Targeted comparisons

The optional command `python3 code/replay.py results build` compares the original and accelerated two-area programs with the scalar engine on six fixed cases of side 24. It also compares both builds of the three-area engine against six records of side 22. These are multi-million-state regression tests.

A single boundary run and an exact-cover run can be repeated after compilation.

~~~sh
python3 code/sweep.py 22 similar build/shapes > build/similar-22.txt
build/cover 22 > build/cover-22.txt
diff -u results/similar-22.txt build/similar-22.txt
diff -u results/cover-22.txt build/cover-22.txt
~~~

### Optional comparison with the original examples

Save the [four-cycle note](https://wwwhomes.uni-bielefeld.de/~achim/no3in/four_cycle_decomposition_note.html) as note.html, preserving the original HTML. Run the command below to parse its SVG data and compare all diagrams with the figure representatives.

~~~sh
python3 code/gallery.py note.html
~~~

The test also compares the three additional examples at positions 4, 12 and 13 in the gallery. The source used on 19 December 2026 had SHA-256 `67c883289c79cff930425074ff0622627bd8eff460c681535066e7aac167f1c7`. Its diagram order or markup could change. This external file is only needed for the gallery comparison.

### Two areas at n = 24 and dependent triples at n = 22

After compilation, the following commands reproduce the axis log and its full geometric search. The worker count controls the number of single-threaded C++ processes. It defaults to two in the shell script. The scheduler sorts results by area pair or triple, independently of the worker count.

~~~sh
build/margins 24 > build/margins-24.txt
diff -u results/margins-24.txt build/margins-24.txt
python3 code/run_dual.py 24 build/margins-24.txt build/engine build/jobs-24 3 > build/dual-24.txt
diff -u results/dual-24.txt build/dual-24.txt
build/tri_margins 22 > build/tri-margins-22.txt
diff -u results/tri-margins-22.txt build/tri-margins-22.txt
python3 code/run_tri.py 22 build/tri-margins-22.txt build/engine build/triple-jobs-22 2 > build/tri-22.txt
diff -u results/tri-22.txt build/tri-22.txt
~~~

For full runs use `WORKERS=3 bash reproduce.sh --full` to change the number of geometric search workers. The two-area log at n = 24 combines jobs from the original two-area program and optimized builds of the same search. Use the supplied engine to repeat them. For two areas the implementations use the same rank, row tie break and diagonal tests. They are variants of one algorithm. Compilation with `-DFORCE_SCALAR` disables the optional AVX-512 row operations in `engine.cpp`. Both versions are built and compared on small three-area problems, and the 27 additional cyclic cases are replayed in scalar mode. The determinant-based exact-cover code provides a separate algorithm.

For a short targeted test use the command below. It selects areas 4 and 12 on side 8. The mask 14 permits one, two or three occurrences of the smaller area. Both two-area orbits on this grid should appear.

~~~sh
echo "4 12 14" | build/dual 8
~~~

## How to read the records

One or more `solution` lines immediately before a completion record belong to that case. Each tuple a,b,c,d denotes the four corners formed by rows a,b and columns c,d. A zero in the last field of a search record means that no solution was found. The number of recursive calls includes completed leaves and failed states. Different search trees have different node counts.

| Files under results | Record columns | Program |
|---|---|---|
| area-N.txt, similar-N.txt | done, height, width, left column, nodes, hits | shapes.cpp via sweep.py |
| cover-N.txt | area or ratio, n, two key entries, candidates, nodes, hits | cover.cpp |
| mixed.txt | n, candidates, nodes, hits | mixed.cpp using cover.cpp |
| tight.txt | m, r, candidates, nodes, hits | tight.cpp via run_tight.py |
| edge.txt | m, a, candidates, nodes, hits | edge.cpp using tight.cpp via band.py |
| margins-N.txt | n, A, B, k, tables after sums and parity, realizable tables | margins.cpp |
| layouts-N.txt | n, A, B, k, realizable tables, labelled layouts | layouts.cpp |
| dual-N.txt | n, A, B, mask, starts, nodes, hits | dual.cpp or engine.cpp via run_dual.py |
| dual-cover-N.txt | n, A, B, candidates, nodes, hits including single-area leaves | dual_cover.cpp using cover.cpp |
| centered.txt | m, r, candidates, nodes, hits | centered.cpp using tight.cpp via run_centered.py |
| exception-24.txt | n, A, B, mask, starts, nodes, hits | dual.cpp via run_exception.py |
| profiles.txt | n, D, profiles, one-axis permutations, layouts, common-area layouts | profiles.py |
| graphs-22.txt | n, A, B, C, p, q, i, j, cycle rank | area_graphs.py |
| ambiguity-22.txt | n, A, B, C, differences, states, equal totals possible, unequal totals possible | area_graphs.py and ambiguity.cpp |
| projection-N.txt | A, B, C, then m shape codes | tri_projection.cpp |
| certificates-22.txt | one permutation of the 22 coordinate letters per profile | axis_certificates.cpp |
| rigid-22.txt | A, B, C, tables after sums and parity, realizable tables | rigid_inputs.py and rigid.cpp |
| tri-margins-N.txt | n, A, B, C, k, l, tables after sums and parity, realizable tables | tri_margins.cpp |
| tri-N.txt | n, A, B, C, m−2 masks, starts, nodes, hits | engine.cpp via run_tri.py |
| rigid-geo-22.txt | same as tri-N, all positive multiplicities | rigid_inputs.py and engine.cpp |
| high-rank-22.txt | same as tri-N, all positive multiplicities | high_rank.py and engine.cpp |
| shared-22.txt | same as tri-N, all positive multiplicities | shared.py and engine.cpp |
| frontier-22.txt | A, B, C, rank, one or two pairs U,V | frontier.py |
| rank2-22.txt, rank1-22.txt | same as tri-N, all positive multiplicities | search_frontier.py and engine.cpp |
| cyclic-cover-22.txt | n, A, B, C, placements, nodes, hits including subsets | small_cover.py and tri_cover.cpp |
| pooled-22.txt | A, B, C, tables, separate profiles, pooled profiles, two ambiguity flags | pooled.py and pooled_check.cpp |
| same-totals-22.txt | equal-count witnesses, then the ambiguity format restricted to changes of unordered shapes | same_totals.py and ambiguity.cpp |
| outer-22.txt | n, A, B, C, nodes, hits, with a prescribed maximum rectangle | outer.py and outer.cpp |
| outer-cover-22.txt | same as cyclic-cover, no prescribed rectangle | outer_audit.py and tri_cover.cpp |
| forest-22.txt | A, B, C after all exclusions in this revision | audit_frontier.py |
| tri-cover-N.txt | n, A, B, C, candidates, nodes, hits including smaller area sets | cover_inputs.py and tri_cover.cpp |

The area key is (area, 0). The ratio key is the reduced short-to-long ratio. The boundary search may repeat a solution under tied boundary choices. Its raw hits are never used as orbit counts. For a common area or a common ratio, both algorithms agree through n = 22. At n = 24 only the boundary search was run for these conditions. Three specialized pair-label tests share a search engine. The file `band.py` first enumerates the possible one-axis matchings directly for the equality parameters.

## What the two-area files establish

The values A and B are distinct, with A < B. The positive integer k is the number of rectangles of area A. The tables count ordered shape multiplicities, so swapping a non-square rectangle's two sides changes its entry. The axis log includes a row for every triple with at least one table satisfying the separate gap-sum bounds and parities. The Python audit independently generates this set by keeping Pareto-minimal attainable pairs of sums for each parity. In the geometric log, bit k is set when the corresponding realizable table count is positive. Only pairs with a nonempty mask have a geometric job. Each of these jobs must have a completion record.

The margin solver tries the least supported free endpoint or a gap of remaining multiplicity one with fewer placements. It rejects insufficient supplies of individual gaps and excessive required total gap against the free indices. An independent algorithm enumerating actual axis matchings checks every table count through n = 18, using a base-ten representation valid for at most nine pairs. The exact-cover cross-check on all pairs through n = 16 includes single-area solutions in its raw output. The audit removes these before comparing two-area orbits. The full two-area geometry is tested through n = 24. A separate restricted geometric test is included for k = 1 and B at least 144. The latter uses all 98 possible A below 144 for B = 144 and 51 arithmetic survivors for larger B.

## What the three-area files establish

Write A < B < C. Every table in the axis and ambiguity tests uses all three areas. In the projection files a code 3(h−1) + r means height h and area number r, starting at zero. Division gives the width. The certificate file pairs consecutive letters, with A = 0 through V = 21. Sort the eleven absolute differences in each record. The resulting 70,165 distinct profiles must exactly match those used by the projection witnesses on both axes. The audit reconstructs pairings separately for the ambiguity examples. A certificate validates an axis pairing. Collinearity requires the separate geometric test.

The graph log retains every dependent or cyclic triple. Independent ratios have p = q = i = j = 0. Run `python3 code/connectivity.py results/graphs-22.txt` to compare the arithmetic criterion in Theorem 15 with a direct enumeration of cycles without chords. A witness in the ambiguity log gives mode 0 (equal totals) or 1 (different totals), then two lists of eleven ordered shapes. The completion record follows its witnesses. Two witnesses need not use the same margins.

In tri-margins the area counts are k, l and m−k−l. In tri-N bit l of the kth mask (starting at 1) admits the first two counts k,l. These two series are restricted to multiplicatively dependent ratios. The archive also tests all 27 cyclic triples that admit a layout but never a second table at its margins, all 11 independent triples of cycle rank at least three, and all 55 independent triples of rank two with intersecting basis cycles. Fifteen of the 27 are already covered by the dependent series. On side 22 the remaining cyclic triples and every triple with maximum area above 399 have now had geometric tests. The three-area exact-cover series covers all triples through n = 10 and the dependent triples at n = 12 and 14. Leaves using fewer than three areas are discarded for the comparison.

The graph, cycle, projection, ambiguity and geometry checks are separate. The supplied Python audit computes the graph ranks from components, obtains the dependent ratios by prime exponents, checks every projected layout and verifies the recorded area masks. It also recomputes all possible axis profiles through n = 12 for the dependent table counts and the entire projection at n = 10. Run the full mode to repeat all negative searches.

### Fixed margins and remaining cases

Run `python3 code/fibers.py results/graphs-22.txt` to enumerate the equality cases in Theorem 20. The script tests the two possible assignments of interval widths for disjoint supports. For a common cell it computes a nonnegative table by taking one step from the forced signed origin. The witnesses checked in `Fibers.lean` demonstrate both sharp bounds independently of this count.

The searches in revision 4 tested all 45 positive multiplicity vectors for each of the 1,072 cyclic triples in `frontier-22.txt`. The driver requires a fresh working directory per batch and verifies the checksum of its input. After compilation use the commands below to repeat the new geometry separately. The log in each case should match the file of the same name under `results/`.

~~~sh
batch=$(mktemp -d build/repeat.XXXXXX)
python3 code/search_frontier.py . build/engine "$batch/r2" 2 6 > "$batch/rank2-22.txt"
python3 code/search_frontier.py . build/engine "$batch/r1" 1 6 > "$batch/rank1-22.txt"
python3 code/outer.py build/outer "$batch/large" 2 > "$batch/outer-22.txt"
python3 code/small_cover.py results | build/tri_cover 22 > "$batch/cyclic-cover-22.txt"
python3 code/outer_audit.py | build/tri_cover 22 > "$batch/outer-cover-22.txt"
python3 code/audit_frontier.py results forest > "$batch/forest-22.txt"
for path in "$batch"/*.txt; do diff -u "results/$(basename "$path")" "$path"; done
~~~

`audit_frontier.py` reconstructs the strata by graph traversal from the original projection and exclusions. `small_cover.py` samples eight triples per rank with the fewest placements. The high-area search fixes one maximum rectangle by symmetry and keeps all three areas available. `outer_audit.py` independently enumerates boxes and prepares five unanchored exact-cover tests per maximum, including the two extremes in placement count. The two samples provide a second search for 31 triples. Only the full mode repeats the large negative searches automatically.

### Forgetting the axes

Theorem 22 concerns integer moves. Proposition 24 concerns realizable axis pairings before the geometric test. Among the 479 projected triples of positive pooled dimension, 461 already have pairs of witnesses with different unordered shapes in `ambiguity-22.txt`. For the other 18 triples the Python audit and a C++ program enumerate all tables separately. Both flags in `pooled-22.txt` are zero. At fixed totals, 193 independent and 26 dependent triples allow ambiguity. The latter witnesses are checked by reconstructing both axis pairings from their lists of gaps.

Use `python3 code/recover.py results` to reconstruct the ordered table and its symmetrization from the projection witness for each of the 483,698 forest triples before the final area cutoff. The function `recover(steps, rows, cols)` returns a sparse dictionary of cell multiplicities, or `None` if a nonnegative table with those margins is impossible. Use `order(edges)` to compute a leaf elimination order for a forest of ordered cells. For pooled counts supply the same dictionary on both axes. The diagonal must then be halved, and only one copy of each symmetric off-diagonal pair retained. A recovered table alone does not establish axis realizability or geometric feasibility.

## Arithmetic experiment in Section 15

Run `python3 code/two_areas.py` to print the grid side, number of possible areas, number of triples (smaller area, larger area, multiplicity of the smaller), number passing the sum test, and number also passing the parity test. The tests use side lengths between 1 and n−1. They provide necessary conditions only. The optional gallery comparison verifies the identities of the five known examples with two areas as well as their survival of these tests.

## Lean proofs by manuscript statement

The [Lean build](#quick-start-reproduction) prints the axioms of the following declarations in the namespace `Flammenkamp`.

| Manuscript statement | Declaration |
|---|---|
| Theorem 2, strict area implication | Rigidity.lean, area_rigidity |
| Theorem 5, upper bound on the deficit | Band.lean, band_bound |
| Inequality (2) under its semiperimeter and side assumptions | Band.lean, uniform_bound |
| Exclusion of (m−1) by m rectangles for m > 4 | Band.lean, no_near_square |
| Four translated copies with positive even m or m divisible by three | Half.lean, no_half_even and Third.lean, no_half_three |
| Theorem 9, uniqueness of the two layers from both margins | TwoAreas.lean, TwoAreas.unique |
| Theorem 10, numerical bounds and geometric contradiction in normalized coordinates | Exceptional.lean, Exceptional.one_swapped, Exceptional.two_or_more and Exceptional.obstruction |
| Theorem 11, only possible excess above the lower endpoint | Exceptional.lean, Exceptional.only_excess |
| Theorem 11, moments from the completed lists and the resulting divisibility exclusions | Diagonal.lean, Diagonal.moments and Diagonal.exclusions |
| Theorem 14, independent normalized coefficient arrays | ThreeAreas.lean, generate, unique, converse, finite_support |
| Theorem 14, one-dimensional support step and dependent switch | ThreeAreas.lean, endpoints, rotate_inverse, constant_product, switch |
| Corollary 16, normalized arithmetic reductions | TenCases.lean, independent, dependent, distinct |
| Corollary 16, the ten pairs of isolated tables and their axis witnesses | Connectivity.lean, first, second and Powers.lean, dependent1 through dependent8 |
| Theorem 20, numerical bounds, explicit families and axis pairings | Fibers.lean, bounds, witness6, witness8 |
| Theorem 22 and Corollary 23, transposition, the single-hexagon implication and the numerical bound for eleven rectangles | Pooled.lean, flip, single_hex, interval |
| Proposition 25, uniqueness implications under leaf elimination, and symmetrization | Pooled.lean, ordered, pooled, pooled_forest |
| Proposition 26, large sides, endpoint reflection and the three possible dimensions | Outer.lean, long_sides, reflect, side22 |
| Proposition 18, removal of a square using all four corners | Border.lean, border_iff, interior, split_areas, drop_largest |

The listed declarations use at most the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The formalized statements do not rely on compiled decision procedures or the external search logs. In particular the proofs via Laurent polynomials and the general connectivity argument in Theorem 15 are given in the paper. The isolated examples use kernel reduction. Proposition 7, Corollary 8, the numerical strengthening of Proposition 12 and Propositions 13, 17, 19, 24–26 and Corollary 21 depend on exhaustive computations. The Lean files do not establish completeness of the C++ searches.

## Typesetting and figures

The six vector figures are included. Regenerating them with `python3 code/figure.py`, `python3 code/plates.py`, `python3 code/move_figure.py`, `python3 code/cycle_figure.py` and `python3 code/fiber_figure.py` requires ReportLab. The configuration representatives are in [examples.py](code/examples.py). Use `tectonic manuscript.tex` to typeset the article. Tectonic 0.17.0 was used for the supplied copy.

## License

[MIT License](LICENSE) · Copyright (c) 2026 Alex Zah (Alexander Zakharov)

## Citation

For the code, proofs and data, cite [alexzah-droid/flammenkamp-four-cycles](https://github.com/alexzah-droid/flammenkamp-four-cycles) with the tag or commit you used. The accompanying manuscript is anonymous.

> *[Area rigidity and shape restrictions for four-cycle no-three-in-line configurations](manuscript.pdf).* Anonymous research draft, revision 4, 19 December 2026. [Source, proofs and computation logs](https://github.com/alexzah-droid/flammenkamp-four-cycles/tree/v4).

The manuscript describes the role of AI assistance and the need for independent review. It makes no claim of publication or priority.
