# Sharp Equitable DP-Coloring Thresholds

**Peiwei Wu and Qian Peng** · December 12, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

For graphs of maximum degree at most $D$, the equitable and strongly equitable DP-coloring thresholds satisfy
$$
g(D)=g_{\mathrm{se}}(D)=2D+1 \qquad (0\le D\le 3).
$$
In particular, both thresholds are seven for subcubic graphs. For every $k\ge 2D+1$ in these degrees, the graph and $k$ determine a partition into full blocks of size $k$ and a possible smaller block. Every $k$-cover admits a DP-coloring injective on each block.

For arbitrary $D\ge 1$, every prescribed partition into blocks of size at most $k$ works when $k\ge 30D$. For a graph of order $n\ge 1$ and maximum degree $\Delta$, taking $k=n$ gives an injection for every $n$-cover if $\Delta\le 3$ and $n>2\Delta$, or if $n\ge 30\Delta$.

For $D\ge 4$ and $2D+1\le k\le \binom{D}{2}+3$, we construct a high-girth $D$-regular graph of order divisible by $k$. For every choice of the $k$-set $X$ there is a plain $k$-cover and a balanced exterior coloring that does not extend injectively to $X$.

For $k=2$, the component orders of a forest determine whether every cover admits a strongly equitable coloring. Every failure at $k\le 2$ has a plain witness.

## Files

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | Manuscript |
| [main.tex](main.tex) | LaTeX source with references and tables |
| [verify_sharp_edp.py](verify_sharp_edp.py) | Standalone Python verifier |
| [README.md](README.md) | Results and reproduction instructions |
| [CITATION.cff](CITATION.cff) | Citation and contact details |
| [.zenodo.json](.zenodo.json) | Preprint metadata |
| [LICENSE](LICENSE) | MIT license |

## Verification

Run these commands from the directory containing the files. The verifier uses Python 3.8 or later and only the standard library. It requires no input files. A successful run ends in `PASS`, and `cmp` exits silently when the outputs agree.

```sh
out=$(mktemp -d)
OMP_NUM_THREADS=1 python3 -W error -I -B verify_sharp_edp.py > "$out/normal.txt"
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_sharp_edp.py > "$out/optimized.txt"
cmp "$out/normal.txt" "$out/optimized.txt"
tail -n 1 "$out/normal.txt"
```

The proof of Lemma 2.1 uses the two tables in Section 3. The verifier generates 57 graphs and 122 list patterns without imposing a palette bound. The 26 exact tests include 7,807 injections and 473,783 recursive visits. `verify_sharp_edp.py` compares the live census against embedded reference tuples matching Tables 1 and 2 of `main.tex`. It does not parse the TeX source.

The remaining tests check examples and intermediate claims in the analytic proofs.

- Direct matching enumeration on 237 small boards and 48,172 candidate injections for the lower bounds.
- Integer coefficient identities, grouping moves, row exchanges, switches with a fixed assignment, and quota boundaries.
- All 915 component-order partitions through order 16, including the empty partition, with 19,851 vectors of load differences in absolute value. The binary selection rule is tested on 91,410 ordered instances on three names through order five.
- All 129 nonisomorphic nine-vertex forests of maximum degree at most four. The verifier constructs the residual lists and internal matchings and checks nonextension by an independent assignment search.
- Negative controls for invalid matchings, erroneous quotas, altered table entries, and failures of the component inequalities.

## Build

The bibliography is included in the source. Run Tectonic from the same directory.

```sh
tectonic main.tex
```

## Citation and license

Peiwei Wu and Qian Peng. *Sharp Equitable DP-Coloring Thresholds*. Preprint, December 12, 2026. [Citation metadata](CITATION.cff).

Copyright (c) 2026 Peiwei Wu and Qian Peng. Released under the [MIT License](LICENSE).
