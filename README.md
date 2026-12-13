# Sharp Equitable DP-Coloring Thresholds

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485) · December 13, 2026 · v2.0.0  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Standalone verifier](verify.py) · [Citation](CITATION.cff)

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

## Build

The bibliography is included in the source. Run Tectonic in this directory.

```sh
tectonic main.tex
```

## Citation and license

Peiwei Wu and Qian Peng. *Sharp Equitable DP-Coloring Thresholds*. Preprint, December 13, 2026. [Citation metadata](CITATION.cff).

Copyright (c) 2026 Peiwei Wu and Qian Peng. Released under the [MIT License](LICENSE).
