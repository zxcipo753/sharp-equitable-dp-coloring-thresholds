#!/usr/bin/env python3
"""Exact finite checks for Sharp Equitable DP-Coloring Thresholds.

All chain indices are cardinalities. The manuscript gives the general proof.
These tests use only the standard library and require no input files.
"""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

import argparse
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb


def need(cond, context):
    if not cond:
        raise RuntimeError(str(context))


def recip(x):
    return Fr(x.denominator, x.numerator)


def pairs(n):
    return list(combinations(range(n), 2))


def graph_data(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        need(0 <= i < n and 0 <= j < n and i != j and j not in adj[i],
             ("not simple", i, j))
        adj[i].add(j)
        adj[j].add(i)
    return adj


def graphs(n):
    es = pairs(n)
    for mask in range(1 << len(es)):
        yield [e for i, e in enumerate(es) if mask >> i & 1]


def quotas(n, k):
    return (n - 1) // k + 1, (n - 1) % k + 1


def strong(load, n, k):
    s, t = quotas(n, k)
    return max(load, default=0) <= s and sum(c == s for c in load) <= t


def cover(n, k, edges, kind, seed=1, lists=None):
    if lists is None:
        lists = [tuple(range(k))] * n
    rules = []
    state = 13 + seed
    for i, j in edges:
        perm = list(range(k))
        if kind in ("shuffle", "partial"):
            for c in reversed(range(1, k)):
                state = (state * 48271) % 2147483647
                w = state % (c + 1)
                perm[c], perm[w] = perm[w], perm[c]
        elif kind == "partners":
            perm = [(c ^ 1) if (c ^ 1) < k else c for c in range(k)]
        elif kind == "shift":
            perm = [(c + 1) % k for c in range(k)]
        elif kind == "reflect":
            perm = [(i * j + 1 - c) % k for c in range(k)]
        else:
            need(kind == "identity", kind)
        rules.append((i, j, tuple((lists[i][c], lists[j][perm[c]]) for c in range(k)
                                  if kind != "partial" or (c + i + j + seed) % 3)))
    return tuple(lists), tuple(rules)


def adjacency(instance):
    lists, rules = instance
    graph_data(len(lists), [(i, j) for i, j, _ in rules])
    a = [[] for _ in lists]
    for row in lists:
        need(len(set(row)) == len(row), "repeated name")
    for i, j, es in rules:
        f, g = dict(es), {b: x for x, b in es}
        need(len(es) == len(f) == len(g) and set(f) <= set(lists[i])
             and set(g) <= set(lists[j]), "invalid matching")
        a[i].append((j, g))
        a[j].append((i, f))
    return a


def legal(instance, colors):
    lists, rules = instance
    return (len(colors) == len(lists)
            and all(c in row for row, c in zip(lists, colors))
            and all((colors[x], colors[y]) not in es for x, y, es in rules)
            and strong(Counter(colors).values(), len(lists), len(lists[0])))


def solve(instance):
    lists, _ = instance
    n, k = len(lists), len(lists[0])
    need(all(len(row) == k for row in lists), "ragged search")
    a = adjacency(instance)
    s, t = quotas(n, k)
    colors = [None] * n
    cnt = Counter()

    def visit(rem, full):
        if not rem:
            return tuple(colors)
        best = None
        for x in rem:
            banned = {f.get(colors[j]) for j, f in a[x]}
            choices = [c for c in lists[x] if c not in banned and cnt[c] < s
                       and (cnt[c] < s - 1 or full < t)]
            if not choices:
                return None
            if best is None or len(choices) < len(best):
                best, v = choices, x
        for c in sorted(best, key=lambda b: (cnt[b], b)):
            colors[v] = c
            cnt[c] += 1
            sol = visit(tuple(y for y in rem if y != v), full + (cnt[c] == s))
            if sol is not None:
                return sol
            cnt[c] -= 1
            colors[v] = None
        return None

    return visit(tuple(range(n)), 0)


def has_solution(instance):
    sol = solve(instance)
    need(sol is not None and legal(instance, sol), ("bad witness", instance, sol))
    return sol


def bip(d):
    return list(product(range(d), range(d, 2 * d)))


def cycle(n, h):
    return [(i, (i + j) % n) for i in range(n) for j in range(1, h + 1)]


def sample(case, full):
    count = 0
    for d in (4, 5):
        k = 2 * d + 1
        n = [k, k, 2 * k, 2 * k + 1][case]
        edges = [pairs(d + 1), bip(d), pairs(d + 1) + [(i+k, j+k) for i, j in bip(d)],
                 cycle(n, d // 2)][case]
        need(max(map(len, graph_data(n, edges))) <= d, "sample degree")
        for seed, kind in enumerate(["partners", "shift", "reflect"] +
                                    ["shuffle"] * (30 if full else 2)):
            sol = has_solution(cover(n, k, edges, kind, seed))
            need(sorted(Counter(sol).values()) ==
                 sorted([n // k + (i < n % k) for i in range(k)]), "plain quotas")
            count += 1
    return count


def test_coloring(which, full):
    if which == 1:
        for d in range(1, 6):
            need(solve(cover(d+1, 2*d, pairs(d+1), "partners")) is None, d)
        return 5
    if which == 2:
        for d in range(1, 6 if full else 5):
            need(solve(cover(2*d, 2*d, bip(d), "shift")) is None, d)
        return 5 if full else 4
    if which == 3:
        total = 0
        for d in range(1, 10 if full else 6):
            for left in combinations(range(2*d), d):
                need(any((x+1) % (2*d) not in left for x in left), left)
                total += 1
        return total
    if 4 <= which <= 7:
        return sample(which - 4, full)
    if which in (8, 9):
        count = 0
        for d in (1, 2, 3, 4, 5, 8):
            k = 2*d + 1
            for n in [k, k+1, 2*k-1, 2*k, 3*k+1]:
                ls = [tuple(range(k-1)) + (k+i,) if which == 8
                      else tuple((i+2*j) % (k+4) for j in range(k)) for i in range(n)]
                edges = cycle(n, d // 2) if d > 1 else [(0, 1)]
                inst = cover(n, k, edges, "partial" if which == 8 else "shuffle", n, ls)
                has_solution(inst)
                count += 1
        return count
    if which == 10:
        count = 0
        for d in range(1, 10):
            for k in (2*d+1, 2*d+2, 3*d+4):
                sol = has_solution(cover(d+1, k, pairs(d+1), "partners"))
                need(len(set(sol)) == d+1, "injection")
                count += 1
        return count
    if which == 11:
        count = 0
        for d in range(1, 7):
            k = 2*d+1
            n = k*(d+1)
            edges = [(j*(d+1)+i, j*(d+1)+l) for j in range(k) for i, l in pairs(d+1)]
            rules = [(i, j, ((0, 1), (1, 0))) for i, j in edges]
            colors = tuple(j for j in range(k) for _ in range(d+1))
            need(legal(([tuple(range(k))]*n, rules), colors), "disjoint cliques")
            count += 1
        return count
    if which == 12:
        bad = ([(0, 1, 2)]*4, [(0, 1, ((2, 1),)), (1, 2, ((1, 0),))])
        candidate = (0, 0, 1, 1)
        need(all(c in row for c, row in zip(candidate, bad[0])), "membership")
        need(all((candidate[i], candidate[j]) not in M for i, j, M in bad[1]), "DP legality")
        need(sorted(Counter(candidate).values()) == [2, 2], "cap and excess")
        need(not legal(bad, candidate), "excess full classes")
        f = has_solution(bad)
        need(sorted(Counter(f).values()) == [1, 1, 2], f)
        return 2
    if which == 13:
        # Both arcs exist at the original state but the combined shift conflicts.
        inst = ([(0, 1, 2)]*2, [(0, 1, ((1, 2),))])
        a = adjacency(inst)
        need(a[0][0][1].get(1) != 1 and a[1][0][1].get(0) != 2, "arcs")
        need(legal(inst, (0, 1)) and legal(inst, (0, 2))
             and not legal(inst, (1, 2)), "simultaneous shift")
        return 3
    if which == 14:
        inst = ([(0, 1, 2)]*6, [(i, i+3, ((i, 0),)) for i in range(3)])
        need(not any(legal(inst, (0, 1, 2)+p) for p in permutations(range(3))), "exterior")
        need(legal(inst, (1, 2, 0, 0, 1, 2)), "changed exterior")
        return 7
    if which == 15:
        count = 0
        for perm in permutations(range(3)):
            for other in permutations(range(3)):
                ins = ([(0, 1, 2)]*4, [(0, 1, tuple(enumerate(perm))),
                                        (2, 3, tuple(enumerate(other)))])
                exact = next((f for f in product(range(3), repeat=4) if legal(ins, f)), None)
                need(exact is not None and legal(ins, solve(ins)), perm)
                count += 1
        return count
    raise ValueError(which)



def psd(matrix, strict=False):
    """Symmetric Schur complements. Zero pivots must have a zero column."""
    a = [row[:] for row in matrix]
    n = len(a)
    for i in range(n):
        x = a[i][i]
        if x < 0 or (strict and not x):
            return False
        if not x:
            if any(a[j][i] for j in range(i+1, n)):
                return False
            continue
        for j in range(i+1, n):
            if a[j][i]:
                c = a[j][i] * recip(x)
                for l in range(i+1, j+1):
                    a[j][l] -= c * a[l][i]
    return True


def token(n, es, u):
    us = list(map(frozenset, combinations(range(n), u)))
    index = {s: i for i, s in enumerate(us)}
    mat = [[0] * len(us) for _ in us]
    for i, s in enumerate(us):
        for a, b in es:
            if (a in s) != (b in s):
                j = index[s ^ {a, b}]
                mat[i][i] += 1
                mat[i][j] += 1
    return us, mat


def diag_minus(diag, a, scale=1):
    return [[(diag[i] if i == j else 0)-scale*c for j, c in enumerate(row)]
            for i, row in enumerate(a)]


def quadratic(mat, f):
    return sum(f[i]*a*f[j] for i, row in enumerate(mat) for j, a in enumerate(row))


def test_spectral(which, full):
    count = 0
    if which in (16, 17, 18):
        for m in range(1, 33 if full else 10):
            for j in range(m+1):
                if which == 16:
                    # Degree counts in the two state spaces of a star.
                    need(comb(m-1, j)*j == (comb(m-1, j-1)*(m-j) if j else 0), (m, j))
                    count += 1
                    continue
                for den in (2, 3, 4, 11):
                    for num in range(-1, den+2):
                        a = 4*m*num*num + 2*den*(den-2*num)*j - j*den*den
                        b = a + 2*den*(den-2*num)*m + (2*j-m)*den*den
                        if which == 17:
                            need(a == 4*num*num*(m-j)+(den-2*num)**2*j and
                                 b == (den-2*num)**2*(m-j)+4*(den-num)**2*j, (a, b))
                        else:
                            need(a*b-j*(m-j)*den**4 ==
                                 4*(den-2*num)**2*(j*den-m*num)**2, (m, j, num))
                        count += 1
    elif which in (19, 20, 21, 22, 23):
        n = 5 if full and which in (19, 20, 22) else 4
        for es in graphs(n):
            adj = graph_data(n, es)
            d = max(map(len, adj))
            for u in range(n+1):
                us, mat = token(n, es, u)
                if which == 19:
                    f = [(5*i+3) % 7-3 for i in range(len(us))]
                    need(quadratic(mat, f) == sum((f[i]+f[j])**2 for i, j in pairs(len(us))
                                                 if mat[i][j]), es)
                    for i, s in enumerate(us):
                        need(mat[i][i] == sum(len(adj[v]-s) for v in s), s)
                if which == 20:
                    for s in us:
                        need(sum(len((adj[v] | {v}) & s) for v in range(n)) ==
                             sum(1+len(adj[v]) for v in s), s)
                if which == 21:
                    for num, den in ((1, 4), (1, 2), (4, 5), (1, 1)):
                        diag = [sum(2*(len(adj[i])+1)*((den-num) if i in s else num)**2
                                    for i in range(n)) for s in us]
                        need(psd(diag_minus(diag, mat, den*den)), (es, u, num, den))
                if which == 22:
                    need(psd(diag_minus([2*(d+1)*u*(n-u)]*len(us), mat, n)), (es, u))
                if which == 23 and u:
                    diag = [sum(d+1+len(adj[i]) for i in s) for s in us]
                    need(psd(diag_minus(diag, mat), True), ("full palette", es, u))
                count += 1
    elif which == 24:
        for n in range(2, 10):
            for u in range(1, n):
                us, mat = token(n, pairs(n), u)
                need(all(sum(row) == 2*u*(n-u) for row in mat), ("complete", n, u))
                count += 1
    elif which == 25:
        for n in range(2, 5):
            for es in graphs(n):
                adj = graph_data(n, es)
                d = max(map(len, adj))
                added = [(i, i+n) for i in range(n) if len(adj[i]) < d]
                lifted = es + [(x+n, y+n) for x, y in es]
                for u in range(1, n):
                    us, a = token(n, es, u)
                    f = {s: i+1 for i, s in enumerate(us)}
                    vs, b = token(2*n, lifted, 2*u)
                    g = [f.get(s & set(range(n)), 0)*f.get(
                         frozenset(i-n for i in s if i >= n), 0) for s in vs]
                    val = 2*sum(t*t for t in f.values())*quadratic(a, list(f.values()))
                    need(quadratic(b, g) == val and
                         quadratic(token(2*n, lifted+added, 2*u)[1], g) >= val, es)
                    count += 1
    elif which == 26:
        for n in range(2, 6):
            for es in graphs(n):
                d = max(map(len, graph_data(n, es)))
                size = n
                ee = es
                for _ in range(d):
                    a = graph_data(size, ee)
                    ee = ee + [(i+size, j+size) for i, j in ee] + [
                        (i, i+size) for i in range(size) if len(a[i]) < d]
                    size *= 2
                need({len(row) for row in graph_data(size, ee)} == {d}, es)
                count += 1
    return count


def params(k, s, t):
    if s <= t+1:
        return [(s, k-t, 1)]
    g = (s+k-1) // (k+1)
    return [(s, k-t, g+1), (s-1, 0, g)]


def endpoint_cases(full):
    ds = list(range(1, 15 if full else 6)) + ([23, 49, 103] if full else [19])
    for d in ds:
        k = 2*d+1
        scales = sorted({2, 3, 4, 5, 6, k, k+1, k+2, k+3, 2*k+4, 3*k+5,
                         10**6+17, 10**25+7})
        for s in scales:
            for t in sorted({j for j in (1, 2, s-3, s-2, s-1, k-1, k) if 1 <= j <= k}):
                for al, delta, ell in params(k, s, t):
                    for r in (range(1, k+1) if d < 24 else
                              sorted({1, d-1, d, d+1, d+2, k-1, k, k-k//7, k-k//3})):
                        p = al*r-delta-1
                        u = (s-1)*k+t-p
                        q = ell*r-delta-1
                        if q >= 0:
                            yield d, al, delta, ell, r, p, u, q


def test_numeric(which, full):
    count = 0
    if which in (27, 28, 29, 30, 31):
        for d in range(1, 20 if full else 7):
            k = 2*d+1
            for r in range(1, k+1):
                for s in range(1, 3*k+5):
                    for t in {1, min(s, k), k, min(max(s-1, 1), k)}:
                        n = (s-1)*k+t
                        if which == 27 and s == 1:
                            b = k-r
                            need(n*r-(k+1)*(n-b-1) == (b+1)*(k+1-n) > 0, (n, b))
                        elif which == 28 and s <= t+1:
                            need((k+1)*((s-1)*r-1) < n*r, (s, t))
                        elif which == 29 and s > t+1:
                            g = (s+k-1)//(k+1)
                            need((k+1)*((s-1-g)*r-1) < n*r, (s, t, g))
                        elif which in (30, 31):
                            for kk in (k+1, k+2, 3*k):
                                nn = (s-1)*kk+t
                                p = nn-s*(kk-r)-1 if which == 30 else (s-1)*r-1
                                need((k+1)*p < nn*r, (s, t, kk))
                        else:
                            continue
                        count += 1
        return count
    for d, al, delta, ell, r, p, u, q in endpoint_cases(full):
        k, N = 2*d+1, d+1
        b = k-r
        if which == 32:
            need(p >= q and u >= al*b+1 and 2*q <= al*r, (al, p, q, u))
        elif which == 33 and al == 2:
            need(q < r and ell == 1, (d, r))
        elif which == 34 and d >= 2 and al >= 3:
            need(5*q <= 2*al*r, (al, q, r))
        elif which == 35 and q > k and r <= d:
            need((k+3)*q <= 3*al*r if d >= 2 else 5*q <= 2*al*r, (d, q))
        elif which == 36 and ell >= 3:
            need(al >= (ell-2)*(k+1)+2 and ell*(k+3) <= 3*al, (ell, al))
        elif 37 <= which <= 43 and r <= d:
            h = N-r
            C = al*h+1
            T = k*C+d*delta
            R = r*C+d*(1+delta)
            for i in {0, min(q, k), q//2, q}:
                a = p-i
                u0 = al*b+1
                M = N*u0-d*a
                P = N*i
                B = r*u0-d*a
                den = M+P
                if which == 37:
                    need((M, B, den) == (T+d*i, R+d*i, T+k*i), (r, i))
                if which == 38:
                    need(M > P and 3*N*P <= 2*r*den and 2*N*P*P < r*den*den, (M, P))
                if which == 39:
                    need(B*den-2*M*P == R*T-k*(h+1)*C*i+d*i*(k-i)+d*(d-1)*delta*i, i)
                if which == 40:
                    if i > k:
                        continue
                    need(r*C > (h+1)*i and B*den > 2*M*P, (h, i))
                if which == 41:
                    if i <= k:
                        continue
                    need(k*C*r*C > (h+1)*i*k*C+d*i*i and B*den > 2*M*P, (h, i))
                if which == 42:
                    # Evaluate the two possible extreme cut sizes at actual u.
                    for cut in (0, d*min(a, u)):
                        need((r*u-cut)*den**2 > 2*M*M*N*i+2*P*P*(N*u-cut), (r, i))
                if which == 43:
                    # More vacant rows and fewer fixed rows than the extrema.
                    for remove in {a, a//2}:
                        v = u + remove
                        e = d*(a-remove)
                        need((r*v-e)*den**2 > 2*M*M*N*i+2*P*P*(N*v-e), (d, r, v))
                count += 1
            continue
        elif 44 <= which <= 49 and r > d:
            if which == 44 and b and q >= u:
                need(3*b < k and u*(k+b) > 2*b*(q+u), (d, b))
            elif which == 45 and b and q >= 3*u:
                need(2*N*u > (b+1)*(q+u), (u, q))
            elif which == 46 and b and u <= q < 3*u:
                need(8*(d-b)*u > N*(q+u), (u, q))
            elif which == 47 and 7*b >= k and 3*b < k and d >= 4:
                need(16*b*(d-b) >= N*(k+b), (d, b))
            elif which == 48 and d <= 3 and b and q >= u:
                need(8*(d-b)*u > N*(q+u), (d, b))
            elif which == 49 and q < u and b:
                for j in (0, d//2, d):
                    need(r-j >= 1+(d-j) and 2*q < q+u, (q, u))
            else:
                continue
        else:
            continue
        count += 1
    return count



# Sparse exact chains. A basis monomial consists of (row, slot) pairs,
# with the special row n used only to encode the unused-slot exterior algebra.
def add(dst, src, scale=1):
    if scale:
        for f, v in src.items():
            a = dst.get(f, 0) + v*scale
            if a:
                dst[f] = a
            elif f in dst:
                del dst[f]


def scaled(v, s):
    return {f: s*b for f, b in v.items() if s*b}


def sign(f):
    if len(set(f)) < len(f):
        return 0
    return (-1)**sum(x > y for i, x in enumerate(f) for y in f[i+1:])


def boundary(v):
    out = {}
    for f, a in v.items():
        for i in range(len(f)):
            add(out, {f[:i]+f[i+1:]: a}, (-1)**i)
    return out


def wedge(x, y):
    out = {}
    for f, a in x.items():
        for g, b in y.items():
            h = f+g
            add(out, {tuple(sorted(h)): a*b}, sign(h))
    return out


def map_chain(v, func):
    out = {}
    for f, a in v.items():
        h = tuple(func(x) for x in f)
        add(out, {tuple(sorted(h)): a}, sign(h))
    return out


def project(v):
    return map_chain(v, lambda x: x[1])


def reduce_column(col, pivots, preimage=None):
    while col:
        p = max(col)
        if p not in pivots:
            break
        c, x = pivots[p]
        fac = -col[p]
        add(col, c, fac)
        if preimage is not None:
            add(preimage, x, fac)


def basis(cols):
    pivots = {}
    for x in cols:
        col = dict(x)
        reduce_column(col, pivots)
        if col:
            p = max(col)
            pivots[p] = (scaled(col, recip(col[p])), None)
    return pivots


def fill(cols, target):
    pivots = {}
    rem, ans = dict(target), {}
    for v in cols:
        if not rem:
            break
        c = boundary(v)
        x = dict(v)
        reduce_column(c, pivots, x)
        if c:
            p = max(c)
            inv = recip(c[p])
            pivots[p] = (scaled(c, inv), scaled(x, inv))
            if p == max(rem):
                reduce_column(rem, pivots, ans)
    need(not rem, ("unfilled", len(rem)))
    out = scaled(ans, -1)
    need(boundary(out) == target, "filling boundary")
    return out


def betti(levels):
    dimensions = [len(basis(xs)) for xs in levels]
    ranks = [len(basis(boundary(v) for v in xs)) for xs in levels]+[0]
    ret = [a-ranks[i]-ranks[i+1] for i, a in enumerate(dimensions)]
    need(min(ret) >= 0, "negative homology")
    return ret


def real_faces(instance, copies):
    lists, _ = instance
    adj = adjacency(instance)
    levels = [[] for _ in range(len(lists)+1)]
    selected, chosen = [], {}

    def visit(i):
        levels[len(selected)].append(tuple(selected))
        for row in range(i, len(lists)):
            for name in lists[row]:
                if any(j in chosen and f.get(chosen[j]) == name for j, f in adj[row]):
                    continue
                chosen[row] = name
                for slot in copies.get(name, ()):
                    selected.append((row, slot))
                    visit(row+1)
                    selected.pop()
                del chosen[row]

    visit(0)
    return levels


def as_chains(levels):
    return [[{f: 1} for f in lev] for lev in levels]


def colors_betti(instance, copies):
    return betti(as_chains(real_faces(instance, copies)))


def mark_sum(instance, copies):
    # Enumerate links directly from the underlying face poset.
    levels = real_faces(instance, {c: (c,) for c in copies})
    out = [0]*len(levels)
    for lev in levels:
        for mark in lev:
            weight = 1
            for _, c in mark:
                weight *= len(copies[c])-1
            if not weight:
                continue
            link = [[] for _ in range(len(levels)-len(mark))]
            for layer in levels[len(mark):]:
                for f in layer:
                    if set(mark) <= set(f):
                        link[len(f)-len(mark)].append(tuple(x for x in f if x not in mark))
            for i, b in enumerate(betti(as_chains(link))):
                out[i+len(mark)] += weight*b
    return out


class Slots:
    def __init__(self, n, k, m, split):
        self.n, self.k, self.m = n, k, m
        self.s, self.t = s, t = quotas(n, k)
        self.E = tuple(range(s*m))
        self.L = s*m-n
        self.B1 = (s-1)*(m-k)
        self.split = split
        self.g = (s+k-1)//(k+1) if split else 0
        self.B2 = (s-1-self.g)*(m-k)
        self.first = tuple(range(0, m*s, s)) if split else ()
        self.tail = []
        for a in range(m):
            start, end = a*s, (a+1)*s
            if split:
                for i in range(start+1, end, k+1):
                    self.tail.append(tuple(range(i, min(i+k+1, end))))
            else:
                self.tail.append(tuple(range(start, end)))
        self.groups = [(x,) for x in self.first]+self.tail
        need(sorted(x for g in self.groups for x in g) == list(self.E), "slot partition")
        need(self.L-self.B1 == m-t, "top dummy distinctness")

    def indices(self, T):
        return [tuple(x for x in g if x in T) for g in self.groups if any(x in T for x in g)]

    def perms(self, T):
        groups = self.indices(T)
        for y in product(*(permutations(g) for g in groups)):
            img = dict(zip((x for g in groups for x in g), (x for g in y for x in g)))
            yield img, sign(tuple(img[x] for x in T))

    def info(self, T):
        whole = any(set(g) <= set(T) for g in self.tail)
        if not self.split:
            return (1, self.L, self.B1) if whole else (2, self.B1, self.B1)
        if set(T) & set(self.first):
            return 3, self.L, self.B2
        return (4, self.B1, self.B2) if whole else (5, self.B2, self.B2)

    def dummy(self, T, j):
        first = [x for x in self.first if x in T]
        means = [g for g in self.tail if set(g) <= set(T)]
        indiv = [x for x in T if x not in first]
        if j < 0 or j > self.L:
            return
        for a in range(min(len(first), j)+1):
            if self.split and j-a > self.B1:
                continue
            for b in range(min(len(means), j-a)+1):
                if j-a-b > self.B2:
                    continue
                for fs in combinations(first, a):
                    for ms in combinations(means, b):
                        for single in combinations(indiv, j-a-b):
                            v = {(): 1}
                            for g in [(x,) for x in fs]+list(ms)+[(x,) for x in single]:
                                v = wedge(v, {((self.n, x),): Fr(1, len(g)) for x in g})
                            if v:
                                yield v

    def real(self, inst, T):
        return real_faces(inst, {a: tuple(x for x in T if x//self.s == a)
                                 for a in range(self.m)})

    def tensors(self, inst, T, j):
        fs = self.real(inst, T)
        for i in range(max(j-self.L, 0), min(self.n, j)+1):
            if not fs[i]:
                continue
            for v in self.dummy(T, j-i):
                for f in fs[i]:
                    yield {f+h: b for h, b in v.items()}


def transport(v, perm):
    return map_chain(v, lambda x: (x[0], perm[x[1]]))


def alternate(v, actions):
    out = {}
    for perm, sg in actions:
        add(out, transport(v, perm), sg)
    return scaled(out, Fr(1, len(actions)))


def chain_witness(instance):
    # Implement the orbit construction in Section 7, with explicit boundaries.
    lists, _ = instance
    n, k = len(lists), len(lists[0])
    m = len(set().union(*lists))
    s, t = quotas(n, k)
    d = max(map(len, adjacency(instance)))
    model = Slots(n, k, m, s >= t+2 and k == 2*d+1)
    group = list(model.perms(model.E))
    cache = {(): {(): 1}}
    for j in range(1, len(model.E)+1):
        for T in combinations(model.E, j):
            rhs = {}
            for child, coeff in boundary({T: 1}).items():
                add(rhs, cache[child], coeff)
            need(not boundary(rhs), "target cycle")
            if T not in cache:
                acts = list(model.perms(T))
                # Signed orbit sums span the alternating component.
                x = fill((alternate(v, acts) for v in model.tensors(instance, T, j)), rhs)
                for pi, _ in group:
                    order = tuple(pi[z] for z in T)
                    key = tuple(sorted(order))
                    y = scaled(transport(x, pi), sign(order))
                    need(key not in cache or cache[key] == y, ("orbit", key))
                    cache[key] = y
            need(boundary(cache[T]) == rhs and project(cache[T]) == {T: 1}, ("projection", T))
    for f in cache[model.E]:
        if len({x for _, x in f}) == len(model.E):
            colors = tuple(x//s for v, x in f if v < n)
            need(legal(instance, colors), colors)
            return colors, len(cache)
    raise RuntimeError("no top monomial")



def small_laplacian(instance, copies, q):
    # Assemble the weighted matrix from actual boundary columns, with rational
    # unit vectors on one or two clones. Then check a form lower bound obtained
    # with 2|ab| <= a^2+b^2 on permitted exchanges.
    levels = real_faces(instance, copies)
    w = {}
    for cs in copies.values():
        need(len(cs) in (1, 2), cs)
        for slot, weight in zip(cs, (1,) if len(cs) == 1 else (Fr(3, 5), Fr(4, 5))):
            w[slot] = weight

    def weighted(f):
        return {f[:i]+f[i+1:]: (-1)**i*w[x[1]] for i, x in enumerate(f)}

    fs = levels[q]
    ix = {f: i for i, f in enumerate(fs)}
    lap = [[0]*len(fs) for _ in fs]
    lower = {}
    for i, f in enumerate(fs):
        for b, c in weighted(f).items():
            lower.setdefault(b, {})[i] = c
    cols = list(lower.values())
    for f in levels[q+1]:
        cols.append({ix[g]: v for g, v in weighted(f).items()})
    for c in cols:
        for i, a in c.items():
            for j, b in c.items():
                lap[i][j] += a*b
    rows, rules = instance
    for i, f in enumerate(fs):
        used = {v for v, _ in f}
        cut = sum((v in used) != (y in used) for v, y, _ in rules)
        lap[i][i] -= sum(len(row) for v, row in enumerate(rows) if v not in used)-2*cut
    need(psd(lap), ("weighted form", q))
    return len(fs)


def test_chains(which, full):
    count = 0
    if which in (50, 51):
        for n in range(1, 7):
            for j in range(n+1):
                for f in combinations(range(n), j):
                    x = {tuple((i, i % 3) for i in f): 1}
                    y = {((n+1, 4),): 2, ((n+1, 1),): -1}
                    if which == 50:
                        rhs = wedge(boundary(x), y)
                        add(rhs, wedge(x, boundary(y)), (-1)**j)
                        need(boundary(wedge(x, y)) == rhs and not boundary(boundary(x)), f)
                    else:
                        need(project(boundary(x)) == boundary(project(x)), f)
                        need(bool(project(x)) == (len({i % 3 for i in f}) == j), f)
                    count += 1
    elif which == 52:
        for mode in ["partners", "identity", "partial", "shift"]:
            inst = cover(3, 2, [(0, 1), (1, 2)], mode)
            for q in range(3):
                count += small_laplacian(inst, {0: (0, 1), 1: (2,)}, q)
    elif which == 53:
        # A genuine nonvanishing group on a replicated-clique restriction.
        for d in (1, 2, 3):
            mult = 3 if d == 1 else 2
            edges = [(i+h*(d+1), j+h*(d+1)) for h in range(mult) for i, j in pairs(d+1)]
            instance = cover(mult*(d+1), 2, edges, "partners")
            b = colors_betti(instance, {0: (0,), 1: (1,)})
            need(sum(b) == b[mult] == 1, b)
            count += 1
    elif which == 54:
        for edges in graphs(3):
            for mode in ("partners", "shift", "partial"):
                for r in range(1, 5):
                    ins = cover(3, r, edges, mode)
                    b = colors_betti(ins, {x: (x,) for x in range(r)})
                    d = max(map(len, graph_data(3, edges)))
                    need(all(not b[j] for j in range(3) if 2*(d+1)*j < 3*r), (d, r, b))
                    count += 1
    elif which == 55:
        for edges in graphs(3):
            adj = graph_data(3, edges)
            rows = [tuple(range(len(nei)+1)) for nei in adj]
            for flip in (False, True):
                rules = []
                for i, j in edges:
                    k = min(len(rows[i]), len(rows[j]))
                    rules.append((i, j, tuple((x, k-1-x if flip else x) for x in range(k))))
                b = colors_betti((rows, rules), {i: (i,) for i in range(3)})
                need(b[0] == b[1] == 0, (edges, b))
                count += 1
    elif which == 56:
        # New faces after relaxing a single pair are exactly the shifted link.
        for mode in ("partners", "partial", "reflect"):
            inst = cover(4, 3, cycle(4, 1), mode)
            copies = {i: (i,) for i in range(3)}
            old = real_faces(inst, copies)
            for v, y, es in inst[1]:
                for pair in es:
                    new_rules = [(i, j, tuple(c for c in rules if (i, j, c) != (v, y, pair)))
                                 for i, j, rules in inst[1]]
                    new = real_faces((inst[0], new_rules), copies)
                    mark = {(v, pair[0]), (y, pair[1])}
                    for before, after in zip(old, new):
                        need(set(after)-set(before) == {f for f in after if mark <= set(f)}, mark)
                    count += 1
    elif which in (57, 58):
        for edges in graphs(3):
            for mode in ("shift", "partial", "identity"):
                if which == 57:
                    ins = cover(3, 2, edges, mode)
                    copies = {0: (0, 1), 1: (2, 3)}
                else:
                    ins = cover(3, 2, edges, mode, lists=[(0, 1), (1, 2), (2, 3)])
                    copies = {0: (0,), 1: (1, 2), 2: (3, 4, 5)}
                need(colors_betti(ins, copies) == mark_sum(ins, copies), (edges, mode))
                count += 1
    elif 59 <= which <= 63:
        kind = which-58
        model = Slots(4, 3, 4, False) if kind <= 2 else Slots(7, 3, 4, True)
        # Representatives meeting each possible cone condition.
        for size in range(1, min(7, len(model.E))+1):
            hits = 0
            for T in combinations(model.E, size):
                row, j, _ = model.info(T)
                if row != kind:
                    continue
                xs = [list(model.dummy(T, i)) for i in range(j+2)]
                b = betti(xs)
                need(not xs[-1] and sum(b) == b[j], (row, T, b))
                for i in range(1, j+1):
                    span = basis(xs[i-1])
                    for x in xs[i]:
                        c = boundary(x)
                        reduce_column(c, span)
                        need(not c, (row, T, "not closed"))
                hits += 1
                count += 1
                if hits == (4 if full else 1):
                    break
    elif which in (64, 65):
        for n, k, m in [(3, 2, 3), (4, 3, 5), (7, 3, 4), (10, 3, 4), (16, 3, 4)]:
            s, t = quotas(n, k)
            model = Slots(n, k, m, s >= t+2)
            if which == 64:
                seen = 0
                for v in model.dummy(model.E, model.L):
                    for f in v:
                        used = set(model.E)-{i for _, i in f}
                        need(len(f) == model.L and len({i//s for _, i in f}) >= m-t,
                             ("dummy", f))
                        need(strong(Counter(i//s for i in used).values(), n, k), f)
                        seen += 1
                    if seen >= (3000 if full else 100):
                        break
                need(seen, "no top generator")
                count += seen
            else:
                for j in range(1, min(len(model.E), 7)+1):
                    for T in combinations(model.E, j):
                        row, cap, B = model.info(T)
                        w = len(model.indices(T))
                        h = len({i//s for i in T})
                        if row in (1, 3, 4):
                            ell = {1: 1, 3: 1+model.g, 4: model.g}[row]
                            delta = 0 if row == 4 else k-t
                            need(cap-B == ell*(m-k)+delta and w <= ell*h,
                                 (row, w, h))
                            need(w+B-cap-1 <= ell*(k-m+h)-delta-1, T)
                        elif row == 2:
                            need(j-cap-1 <= (s-1)*(k-m+h)-1, T)
                        else:
                            need(j-cap-1 <= (s-1-model.g)*(k-m+h)-1, T)
                        count += 1
    elif which == 66:
        # Individual generator monomials below the necessary sign degree.
        model = Slots(5, 2, 2, True)
        for T in [model.E, (1, 2, 4, 5), (0, 1, 2, 4), (1, 2)]:
            actions = list(model.perms(T))
            low = len(T)-len(model.indices(T))
            for n in range(low+1):
                hits = 0
                for x in product(T, repeat=n):
                    v = {tuple(enumerate(x)): 1}
                    a = alternate(v, actions)
                    if n < low:
                        need(not a, (n, T, x))
                    elif a:
                        hits += 1
                        need(alternate(a, actions) == a, "signed projection")
                    count += 1
                if n == low:
                    need(hits > 0, "threshold unattained")
    elif which == 67:
        model = Slots(4, 3, 4, False)
        for T in [(0, 1, 2, 3, 4), (0, 2, 4, 6), (0, 1, 2, 3)]:
            actions = list(model.perms(T))
            for j in range(1, model.L+1):
                for x in model.dummy(T, j):
                    need(boundary(alternate(x, actions)) == alternate(boundary(x), actions),
                         (T, j))
                    count += 1
    elif which == 68:
        # Check the tensor product formula by constructing the total differential.
        model = Slots(3, 2, 3, False)
        inst = cover(3, 2, [], "identity", lists=[(0, 1), (1, 2), (0, 2)])
        for T in [(0, 2, 4), (0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 4)]:
            real = betti(as_chains(model.real(inst, T)))
            dummy = betti([list(model.dummy(T, j)) for j in range(model.L+1)])
            total = betti([list(model.tensors(inst, T, j)) for j in range(len(model.E)+1)])
            expected = [0]*len(total)
            for i, a in enumerate(real):
                for j, b in enumerate(dummy):
                    expected[i+j] += a*b
            need(total == expected, (T, total, expected))
            count += 1
    elif which == 69:
        # Alternation can remove a genuine obstruction at exactly the required index.
        inst = cover(6, 3, [(0, 1), (2, 3), (4, 5)], "partners")
        model = Slots(6, 3, 3, False)
        T = (0, 1, 2, 3)
        ordinary = colors_betti(inst, {0: (0,), 1: (1,)})
        need(ordinary[3] == 1, ordinary)
        actions = list(model.perms(T))
        levels = model.real(inst, T)
        c = [[alternate({f: 1}, actions) for f in layer] for layer in levels[:5]]
        need(betti(c)[3] == 0, "alternating obstruction")
        count = sum(map(len, c))
    elif which in (70, 71, 72):
        inst = [cover(2, 3, [(0, 1)], "shift", lists=[(0, 1, 2), (1, 2, 3)]),
                cover(3, 2, [], "identity", lists=[(0, 1), (0, 2), (2, 1)]),
                cover(4, 3, [(0, 1), (2, 3)], "partners")][which-70]
        sol, count = chain_witness(inst)
        n, k = len(inst[0]), len(inst[0][0])
        m = len(set().union(*inst[0]))
        need(count == 2**(m*quotas(n, k)[0]) and legal(inst, sol), "chain solution")
    elif which == 73:
        # A large slot system where several tail groups are incomplete.
        for k in (3, 5, 9, 11, 17):
            for s in (k+3, 2*k+5, 4*k+9):
                model = Slots((s-1)*k+1, k, k+4, True)
                for omitted in range(k):
                    T = tuple(x for g in model.tail for x in g[1:] if x//s >= omitted)
                    kind, j, B = model.info(set(T))
                    need(kind == 5 and j == B and
                         (k+1)*(len(T)-1-j) < model.n*(k-omitted), (k, s, omitted))
                    count += 1
    elif which == 74:
        # The full coefficient can disappear if slot collisions are ignored.
        x = {((0, 2), (1, 2)): 3, ((0, 1), (1, 0)): 1}
        y = {((2, 0),): 1, ((2, 2),): -1}
        need(project(wedge(x, y)) == wedge(project(x), project(y)) == {(0, 1, 2): 1},
             "projection signs")
        count = 4
    return count


def small_forests(order, degree):
    """Unlabeled forests as multisets of trees, including isolated vertices."""
    def code(adj, v, parent):
        return tuple(sorted(code(adj, w, v) for w in adj[v] if w != parent))

    # Every nonsingleton tree loses a leaf to a tree in the preceding layer.
    # The minimum over roots of the sorted subtree codes identifies its type.
    layer = [()]
    trees = [(1, ())]
    for size in range(2, order+1):
        unique = {}
        for edges in layer:
            for v, nbrs in enumerate(graph_data(size-1, edges)):
                if len(nbrs) < degree:
                    new = edges + ((v, size-1),)
                    adj = graph_data(size, new)
                    key = min(code(adj, i, -1) for i in range(size))
                    unique.setdefault(key, new)
        layer = list(unique.values())
        trees.extend((size, edges) for edges in layer)

    def combine(start, offset):
        if offset == order:
            yield ()
            return
        for i in range(start, len(trees)):
            size, edges = trees[i]
            if offset+size > order:
                break
            shifted = tuple((x+offset, y+offset) for x, y in edges)
            for rest in combine(i, offset+size):
                yield shifted+rest

    yield from combine(0, 0)


def barrier_data(d, k, edges):
    """Order by degree and check the surplus identity even if nesting fails."""
    need(2*d+1 <= k <= comb(d, 2)+3, "barrier range")
    adj = graph_data(k, edges)
    order = sorted(range(k), key=lambda i: -len(adj[i]))
    rank = {v: i for i, v in enumerate(order)}
    rows = [{rank[w] for w in adj[v]} for v in order]
    deg = tuple(map(len, rows))
    need(deg[0] <= d, "maximum degree")
    h = d-1
    excess = tuple(deg[i]-(d-i) for i in range(h))
    e_top = sum(x < y < h for x in range(h) for y in rows[x])
    e_rest = sum(h <= x < y for x in range(h, k) for y in rows[x])
    surplus = sum(excess)
    need(surplus+(h-1-e_top)+e_rest == len(edges)-comb(d, 2)-1 <= 1,
         ("surplus identity", d, deg))
    return rows, deg, excess


def barrier_rules(rows, deg, excess):
    """The internal matchings of the proposition, with rows numbered from zero."""
    rules = {}
    if min(excess) < 0:
        return "nested", rules
    need(sum(excess) in (0, 1), "surplus bound")
    if sum(excess):
        j = excess.index(1)
        need(j > 0 and deg[j-1] == deg[j], "tied rows")
        if j-1 in rows[j]:
            rules[j-1, j] = ((9-j, 10-j), (10-j, 9-j))
            return "adjacent", rules
        for i in (j-1, j):
            v = min(rows[i] & {0, 1, 2})
            rules[i, v] = ((9-j, 9-v),)
        return "separate", rules
    if 1 in rows[0]:
        rules[0, 1] = ((9, 8),)
        return "forced", rules
    for i, val in enumerate(deg):
        if val == 2:
            v = min(rows[i] & {0, 1})
            rules[i, v] = ((7, 9-v),)
    return "degree two", rules


def block_injections(residual, rules):
    """Place each name once, largest first. Exhaust all legal branches."""
    colors = [0]*9

    def place(name):
        if not name:
            return 1
        count = 0
        for i, choices in enumerate(residual):
            if not colors[i] and name in choices:
                colors[i] = name
                if all((colors[x], colors[y]) not in ban for (x, y), ban in rules.items()):
                    count += place(name-1)
                colors[i] = 0
        return count

    return place(9)


def test_barrier():
    names = tuple(range(1, 10))
    # Short reduced words in one Cayley component. Left multiplication
    # cancels an initial equal letter. All words used here have length <= 3
    # and are distinguished by the image of the empty word.
    block = ("0", "", "1", "2", "10", "20", "30", "01", "21")
    neighbors = [[w[1:] if w.startswith(a) else a+w for a in "0123"] for w in block]
    edges = [(i, j) for i, j in pairs(9) if block[j] in neighbors[i]]
    rows, deg, excess = barrier_data(4, 9, edges)
    need(deg == (4, 3, 3, 1, 1, 1, 1, 1, 1) and len(edges) == 8, "block degrees")
    need(all({block[j] for j in rows[i]} == set(ns) & set(block)
             for i, ns in enumerate(neighbors)), "induced tree")
    need(set(edges) == {(0, 1), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3),
                        (2, 7), (2, 8)}, "block tree")
    case, rules = barrier_rules(rows, deg, excess)
    need(case == "adjacent" and rules == {(1, 2): ((7, 8), (8, 7))}, "internal ban")

    # Cycle through the names on the exterior, putting the boundary first.
    # Finish its last period. Every further period contributes one of each
    # name and has no nonempty matching incident with it.
    outside = sorted({w for ns in neighbors for w in ns if w not in block})
    need(len(outside) == 20, "crossing endpoints")
    frozen = names*3
    moved = tuple(c % 9+1 for c in frozen)
    need(Counter(frozen) == Counter(moved) == Counter({c: 3 for c in names}), "balance")
    cross = []
    for i, ns in enumerate(neighbors):
        targets = [outside.index(w) for w in ns if w not in block]
        need(len(targets) == 4-deg[i], "crossing degree")
        for omitted, index in enumerate(targets, 6+deg[i]):
            cross.append((i, 9+index, ((omitted, frozen[index]),)))
    inside = [(i, j, rules.get((i, j), ())) for i, j in edges]
    instance = ((names,)*36, inside+cross)
    adj = adjacency(instance)
    need(all(len(adj[i]) == 4 for i in range(9)), "block incidence")

    def available(exterior):
        return [tuple(a for a in names if all((a, exterior[y-9]) not in ban
                                              for x, y, ban in cross if x == i))
                for i in range(9)]

    residual = available(frozen)
    need(residual == [names, names[:8], names[:8]] + [names[:6]]*6, "nested lists")
    need(block_injections(residual, {}) == 1440, "two orders and six free rows")
    need(block_injections(residual, rules) == 0, "frozen obstruction")
    need(available(moved) == [names]*9 and legal(instance, names+moved), "rotation")
    need(Counter(names+moved) == Counter({c: 4 for c in names}), "global loads")

    counts = Counter()
    for forest in small_forests(9, 4):
        rows, deg, excess = barrier_data(4, 9, forest)
        case, rules = barrier_rules(rows, deg, excess)
        bans = [(i, j, ban) for (i, j), ban in rules.items()]
        need(all(j in rows[i] for i, j, _ in bans), "internal edge")
        adjacency(((names,)*9, bans))
        residual = [names[:5+x] for x in deg]
        need(bool(block_injections(residual, {})) == (case != "nested"), "nesting")
        need(block_injections(residual, rules) == 0, ("extension", forest))
        need(legal(((names,)*9, bans), names), "injection after rotation")
        counts[case] += 1
    need(counts == {"nested": 114, "forced": 7, "degree two": 4,
                    "adjacent": 2, "separate": 2}, counts)

    # A path on the top d-1 rows with pendant leaves. Extra rows are
    # isolated, or one more leaf raises the second degree to d.
    for d in (4, 5, 6):
        h, k = d-1, comb(d, 2)+3
        for extra in (0, 1):
            tree = [(i-1, i) for i in range(1, h)]
            path = graph_data(h, tree)
            leaf = h
            for i in range(h):
                for _ in range(d-i+extra*(i == 1)-len(path[i])):
                    tree.append((i, leaf))
                    leaf += 1
            need(leaf == k-1+extra, "representative order")
            _, _, excess = barrier_data(d, k, tree)
            need(sum(excess) == extra, "representative surplus")
    return sum(counts.values())


LABELS = """
Partner obstruction on complete graphs
Cyclic matching obstruction on balanced bicliques
All half-subsets fail cyclic closure
Endpoint injections on padded cliques
Endpoint injections on padded bicliques
Two full blocks with different graph components
Odd circulants with two full blocks and one excess row
Private names with partial matchings
Overlapping translated lists and shuffled matchings
Oversized lists on paired cliques
Explicit balanced witness on the disconnected homology example
Strong quota rejects two full classes on four rows
Individually available moves can conflict
Balanced fixed exterior obstructs a prescribed block
Brute-force cross-check for every pair of three-name permutations
Star degree totals on the two center states
Star diagonal differences as sums of squares
Star determinant factorization over rational parameters
Token quadratic form and cut degree on labeled graphs
Closed neighborhood incidence reversal
Positive semidefiniteness of the local star majorant
Positive semidefiniteness of the uniform token bound
Strict token form for residual lists of size D plus one plus degree
Complete graph equality on the constant vector
Tensor lift and nonnegative intercopy perturbation
Degree completion by repeated doubling
Strict one-block rounding gap
Truncated simplex with no complete name
Truncated simplex with incomplete tail groups
Larger palette with at least one whole group
Larger palette with no whole group
Slot bounds imply the two row budgets
Two-layer rounding in the link degree
Two-fifths bound in the larger layers
Large link degree implies the sharper ratio
Ceiling breakpoints in both split cases
Endpoint substitutions for M B and P
Signs and slope of the optimized star bound
Expansion of the quadratic residual
Short link numerator remains positive
Long link numerator absorbs the quadratic term
Optimized inequality at both cut endpoints
Monotonicity under removing fixed assignments
Vacancy ratio for large residual lists
Interior star parameter at low vacancy density
Quarter parameter at high vacancy density
Concave quadratic in the count of missing names
Small degree boundary cases of the vacancy argument
Residual degree condition for pair deletion
Augmented differential and exterior product rule
Projection commutes with boundary including repeated labels
Weighted Hodge matrices with rational clone weights
Nonzero homology of replicated two-name clique restrictions
Uniform vanishing by exact boundary ranks
Degree plus one lists with irregular row sizes
Relative faces from relaxing one matched pair
Marked-link Betti sum with two clones per choice
Marked-link Betti sum with absent and unequal clone sets
Unused chains with a complete name
Unused chains with partial names only
Unused chains with a distinguished slot
Unused chains with a complete tail group only
Unused chains with all tail groups incomplete
Top unused monomials meet the required number of names
Active group and truncation counts across slot subsets
Transposition cancellation and the first possible sign degree
Signed averages commute with the unused differential
Total homology agrees with tensor decomposition
Alternation removes the replicated-clique obstruction
Chain filling for an injection with different lists
Chain filling with extra names and two slots
Chain filling with DP pairs and a tight strong quota
Incomplete tails across several groups per name
Top exterior coefficient discards colliding assignments
Barrier witness at D=4, k=9: obstructed 9-vertex block and rotated global extension
""".strip().splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("full", "quick", "adversarial", "self-test"),
                        default="full")
    mode = parser.parse_args().mode
    need(len(LABELS) == len(set(LABELS)) == 75, "check registry")
    selections = {
        "full": range(1, 76),
        "quick": (1, 2, 4, 5, 6, 7, 8, 12, 13, 14, 18, 21, 22, 27, 29, 32,
                  35, 39, 41, 42, 45, 46, 48, 52, 55, 58, 61, 64, 66, 70, 74, 75),
        "adversarial": (1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 22, 23, 24,
                        33, 34, 35, 40, 41, 42, 45, 46, 48, 53, 55, 56, 58,
                        60, 62, 63, 64, 66, 69, 72, 73, 74, 75),
        "self-test": (12, 13, 15, 17, 18, 19, 20, 21, 25, 26, 37, 38, 39, 50,
                      51, 52, 54, 56, 57, 58, 59, 61, 67, 68, 70, 71, 74, 75)
    }
    selected = selections[mode]
    for i in selected:
        fn = (test_coloring if i <= 15 else test_spectral if i <= 26
              else test_numeric if i <= 49 else test_chains)
        cnt = test_barrier() if i == 75 else fn(i, mode in ("full", "adversarial"))
        need(cnt > 0, ("empty check", i))
        print("NC-%02d PASS  %s  [%d]" % (i, LABELS[i-1], cnt))
    print("PASS mode=%s named_checks=%d" % (mode, len(selected)))


if __name__ == "__main__":
    main()

