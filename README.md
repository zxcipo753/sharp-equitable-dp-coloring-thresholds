# Sharp Equitable DP-Coloring Thresholds

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485) · December 14, 2026 · v2.1.0  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Release v2.1.0](https://github.com/zxcipo753/sharp-equitable-dp-coloring-thresholds/releases/tag/v2.1.0) · [Zenodo concept DOI 10.5281/zenodo.25115726](https://doi.org/10.5281/zenodo.25115726) · [Manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean 4 formalization](lean/) · [Standalone verifier](verify.py) · [Citation](CITATION.cff)

> **Lean 4.35.0 + Mathlib Formalization Verified (`lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, Rust `nanoda_bin` — 4/4 PASS):** Complete end-to-end formalization of **Theorem 1** (`strongly_equitable_dp_coloring_2D_plus_1`, `injective_dp_coloring_2D_plus_1`), **Corollary 2** (`exact_thresholds_2D_plus_1`, together with the $K_{D,D}$ and $K_{D+1}$ obstructions `lower_bound_kdd_obstruction` and `lower_bound_kd1_obstruction`), **Corollary 10** (`post_coloring_block_partition`), and the structural vanishing theorems (`token_laplacian_vanishing`, `link_homology_vanishing`, `alternating_homology_vanishing`) under [`lean/`](lean/) (`40` files, `7,182` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `63/63` audited targets including `6/6` native Mathlib `rfl` Spec-Gates and `EquitableDPAllD.Audit.verified_bundle`; `lake --wfail build EquitableDPAllD` `0` warnings, `leanchecker --from-export` `50.54s`, `leanchecker-paranoid --from-export` `67.31s`, and independent Rust typechecker `nanoda_bin` checking `31,405` exported declarations / `21,880` theorems in `10.42s` with `0` errors).

## Results

For every integer $D\ge 1$, the three universal thresholds for graphs of maximum degree at most $D$ are

$$
g_{\mathrm{inj}}(D)=g(D)=g_{\mathrm{se}}(D)=2D+1.
$$

Write $n=(s-1)k+t$ with $1\le t\le k$. For every $n\ge1$ and $k\ge2D+1$, every cover with $k$ distinct names per list and arbitrary partial edge matchings admits a DP-coloring with both quotas.

- Each name occurs at most $s$ times.
- At most $t$ names occur $s$ times.

For $n\le k$ the coloring is injective. The injective threshold is defined by requiring this for every order $n=k$ from the threshold onward. The cyclic cover of $K_{D,D}$ at $n=k=2D$ in [Kierstead, Kostochka and Xiang, Example 5](https://arxiv.org/pdf/2605.17783) gives all three lower bounds. For $D=0$ all three thresholds equal one.

The proof bounds a weighted Hodge Laplacian and fills chains that alternate under permutations of slots. Unused slots control the number of names that reach the load cap. A partition into blocks of sizes $k,\ldots,k,t$ with distinct names in each block can be chosen after the coloring. The proof leaves arbitrary prescribed partitions at the sharp threshold and polynomial-time construction as separate questions.

**Extension from a fixed exterior can fail.** For $D\ge4$ and $2D+1\le k\le\binom{D}{2}+3$, there is a finite $D$-regular graph of order divisible by $k$ such that for every $k$-set $X$, some plain $k$-cover and balanced coloring of $G-X$ have no extension injective on $X$. The cover and the exterior coloring may depend on $X$. At $D=4,k=9$, rotating the exterior colors in the displayed example permits a balanced coloring on the same cover.

## Files

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | Typeset manuscript |
| [main.tex](main.tex) | Self-contained LaTeX source with bibliography |
| [lean/](lean/) | Lean 4.35.0 + Mathlib package (`EquitableDPAllD`), audit script, and quadruple-kernel verification reports |
| [verify.py](verify.py) | Exact finite checks using the Python standard library |
| [README.md](README.md) | Results and reproduction instructions |
| [CITATION.cff](CITATION.cff) | Citation and correspondence details |
| [.zenodo.json](.zenodo.json) | Preprint metadata |
| [LICENSE](LICENSE) | MIT license |

## Verification

Run from this directory with Python 3.8 or later. The verifier has no input files or third-party dependencies. The two full runs below should give byte-identical output. The command `cmp` exits silently on agreement.

```sh
set -e
logs=$(mktemp -d)
python3 -W error -I -B verify.py --mode full > "$logs/full.txt"
python3 -W error -I -B -O verify.py --mode full > "$logs/optimized.txt"
cmp "$logs/full.txt" "$logs/optimized.txt"
tail -n 1 "$logs/full.txt"
python3 -W error -I -B verify.py --mode quick
python3 -W error -I -B verify.py --mode adversarial
python3 -W error -I -B verify.py --mode self-test
```

| Mode | Named checks |
| --- | ---: |
| Full, with or without optimization | 75 |
| Quick | 32 |
| Adversarial | 38 |
| Self-test | 28 |

Each successful run prints a final line beginning with `PASS`. The paper proves the general statements analytically. The finite checks use integers and rational numbers.

- **NC-01–15** check coloring examples, obstructions, partial matchings, and loads. NC-12 isolates the full-name quota using a DP-legal assignment with loads $2,2$ and checks a positive witness with loads $1,1,2$.
- **NC-16–49** test token graph forms, star inequalities, and arithmetic at selected endpoint parameters.
- **NC-50–69** check boundary operations, homology dimensions, slot counts, and signed averages. NC-52 tests a weaker diagonal bound with rational copy weights. NC-56 compares face sets after one forbidden pair is relaxed. NC-64 samples top-degree monomials.
- **NC-70–74** include three complete one-group chain fillings (NC-70–72), a bound for incomplete tail groups, and an exterior product sign check. Split groups are tested separately on counts and unused-slot complexes.
- **NC-75** runs in every mode. It tests the nine-row tree of Section 8, its crossing constraints, and the rotation by one on the same cover. It stores the boundary vertices and completes their last nine-name period. Each additional exterior period adds one of every name with no further nonempty matching. The program generates all 129 nonisomorphic nine-vertex forests of maximum degree at most four. The nested lists rule out 114 types. Internal matchings rule out the other 15. It also checks the surplus identity on representative forests for $D=4,5,6$.

## Lean 4 formalization

The [`lean/`](lean/) directory contains the self-contained Lean 4.35.0 + Mathlib (`rev 56a00585`) package `EquitableDPAllD` (`40` source files, `7,182` lines) together with its audit script (`lean/check_lean.py`) and quadruple-kernel verification reports (`lean/axioms_report.txt`, `lean/lean_audit_report.json`, `lean/leanchecker_report.txt`, `lean/leanchecker_paranoid_report.txt`, `lean/nanoda_report.txt`). The compressed NDJSON proof export archive (`equitable_dp_all_d_export.ndjson.gz`, 28.8 MB, SHA-256 `174ce78b35dbba8e0a54e0a5c9a079af586b320e7788ac7753d8d86016a214ea`) is attached to the [v2.1.0 GitHub Release](https://github.com/zxcipo753/sharp-equitable-dp-coloring-thresholds/releases/tag/v2.1.0).

Six headline theorems are locked by definitional (`rfl`) native Mathlib specification gates in `EquitableDPAllD/Audit.lean` and bundled in `EquitableDPAllD.Audit.verified_bundle`:

- `EquitableDPAllD.strongly_equitable_dp_coloring_2D_plus_1` (Theorem 1: strongly equitable DP-coloring for all $D\ge 1$, $k\ge 2D+1$)
- `EquitableDPAllD.injective_dp_coloring_2D_plus_1` (Theorem 1: injective DP-coloring for $n\le k$, $k\ge 2D+1$)
- `EquitableDPAllD.lower_bound_kdd_obstruction` (cyclic $K_{D,D}$ lower-bound obstruction at $n=k=2D$)
- `EquitableDPAllD.lower_bound_kd1_obstruction` (paired $K_{D+1}$ lower-bound obstruction at $k=2D$)
- `EquitableDPAllD.exact_thresholds_2D_plus_1` (Corollary 2: $g_{\mathrm{inj}}(D)=g(D)=g_{\mathrm{se}}(D)=2D+1$ for all $D\ge 1$)
- `EquitableDPAllD.post_coloring_block_partition` (Corollary 10: post-coloring partition into blocks of sizes $k,\ldots,k,t$)

Three additional top-level structural exports are audited alongside 47 intermediate theorems (63 audited targets total, zero `sorry`, zero custom axioms, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- `EquitableDPAllD.token_laplacian_vanishing`
- `EquitableDPAllD.link_homology_vanishing`
- `EquitableDPAllD.alternating_homology_vanishing`

To build and verify the Lean 4 package from source:

```sh
cd lean
python3 check_lean.py --static-only
lake --wfail build EquitableDPAllD
python3 check_lean.py
```

## Build

The bibliography is included in the source. Run Tectonic in this directory.

```sh
tectonic main.tex
```

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## Citation and license

Peiwei Wu and Qian Peng. *Sharp Equitable DP-Coloring Thresholds*. Preprint, December 14, 2026. [Citation metadata](CITATION.cff).

Copyright (c) 2026 Peiwei Wu and Qian Peng. Released under the [MIT License](LICENSE).
