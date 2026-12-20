# Diagonal moments and area restrictions

[Working paper](article.pdf) · [LaTeX](article.tex) · [Prior work](PRIOR_ART.md)

Use the repository root. Python 3 uses only the standard library. The new Lean file requires Lean 4.37.1 and Std. Tectonic needs a populated cache or network access for TeX resources.

~~~sh
(cd paper && shasum -a 256 -c SHA256SUMS)
(cd paper && python3 -B moments.py)
(cd paper && lean Moment.lean)
(cd paper && tectonic article.tex)
~~~

Compare the Python output with [moments.txt](moments.txt). The 15 entries are representatives in [gallery order](https://wwwhomes.uni-bielefeld.de/~achim/no3in/four_cycle_decomposition_note.html), up to square symmetry. Each entry gives the grid side and a list of zero-based row and column endpoints in increasing order within each pair. The check enumerates 24,783 nonempty selections including the two equality cases. It tests stability as well as the basic bound. Lean verifies local algebra, the charging inequality, the capacity step, the endpoint exchange identity and the final implication for a small slack. The geometric arguments and finite searches are outside this formalization.

For the older classifications run `python3 -B code/check.py` from the root to audit saved logs. Use `bash reproduce.sh --full` for the much longer recomputation in a separate clean checkout. See the [original instructions](../README.md) for dependencies. The figures come from the parent repository. This short paper intentionally omits the ongoing three-area enumeration.
