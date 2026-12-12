#!/usr/bin/env python3
"""Verification for Sharp Equitable DP-Coloring Thresholds.

Run with Python 3.8 or later. No data files or third-party packages are needed.
Vertex and name indices start at zero. A graph stores neighbor masks, and
a board stores the masks of listed names. The proof computation generates
its graphs, supports, and injections before comparing the two tables.
"""
import ast
import itertools
from collections import Counter
from functools import lru_cache
from pathlib import Path


def require(value, message):
    if not value:
        raise ValueError(message)


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


@lru_cache(None)
def size(bits):
    return bin(bits).count("1")


def union(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def graph(n, edges):
    rows = [0] * n
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, "invalid edge")
        require(not (rows[u] >> v & 1), "duplicate edge")
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def edges(g):
    return [(i, j) for i, row in enumerate(g) for j in indices(row) if i < j]


def connected(g):
    reached = 1
    while True:
        more = reached | union(g[i] for i in indices(reached))
        if more == reached:
            return size(reached) == len(g)
        reached = more


def relabel(g, order):
    return tuple(sum(1 << j for j, v in enumerate(order) if g[u] >> v & 1)
                 for u in order)


def standard(g):
    groups = [tuple(i for i, row in enumerate(g) if size(row) == d)
              for d in sorted(set(map(size, g)))]
    return min(relabel(g, sum(parts, ())) for parts in
               itertools.product(*(itertools.permutations(b) for b in groups)))


@lru_cache(None)
def connected_sevens():
    # Root the set at a degree-three edge. Only the ten pairs off the edge vary.
    tail = list(itertools.combinations(range(2, 7), 2))
    answers = set()
    counts = []
    for common in (0, 1, 2):
        fixed = [(0, 1), (0, 2), (0, 3)]
        fixed += [(1, i) for i in range(2, 2 + common)]
        fixed += [(1, i) for i in range(4, 6 - common)]
        count = 0
        for mask in range(1 << len(tail)):
            g = graph(7, fixed + [tail[i] for i in indices(mask)])
            if max(map(size, g)) <= 3 and connected(g):
                answers.add(standard(g))
                count += 1
        counts.append(count)
    return sorted(answers), tuple(counts)


def path(first, n):
    return [(v, v + 1) for v in range(first, first + n - 1)]


def cycle(first, n):
    return path(first, n) + [(first, first + n - 1)]


def shapes():
    yield "edge+point", 1, graph(3, [(0, 1)])
    yield "P5", 2, graph(5, path(0, 5))
    yield "C5", 2, graph(5, cycle(0, 5))
    yield "C4+point", 2, graph(5, cycle(0, 4))
    yield "C3+edge", 2, graph(5, cycle(0, 3) + [(3, 4)])
    sevens, counts = connected_sevens()
    print("Rooted connected counts", *counts)
    for g in sorted(sevens, key=lambda f: len(edges(f))):
        yield "connected-" + str(len(edges(g))), 3, g
    k4 = list(itertools.combinations(range(4), 2))
    yield "K4+P3", 3, graph(7, k4 + [(4, 5), (4, 6)])
    yield "K4+C3", 3, graph(7, k4 + cycle(4, 3))
    yield "prism+point", 3, graph(7, cycle(0, 3) + cycle(3, 3) +
                                  [(i, i + 3) for i in range(3)])
    yield "K33+point", 3, graph(7, [(u, v) for u in (0, 2, 4) for v in (1, 3, 5)])


@lru_cache(None)
def drop(g, x):
    low = (1 << x) - 1
    return tuple((row & low) | ((row >> (x + 1)) << x)
                 for i, row in enumerate(g) if i != x)


def counts_after(g, lengths, support, x):
    return tuple(s - (support >> y & 1) - (g[x] >> y & 1)
                 for y, s in enumerate(lengths) if y != x)


def realizable(lengths, family):
    # Removing a support through any fixed positive coordinate is complete.
    @lru_cache(None)
    def rec(t):
        if max(t) == 0:
            return True
        i = t.index(max(t))
        for mask in family:
            if mask >> i & 1:
                part = tuple(a - (mask >> j & 1) for j, a in enumerate(t))
                if min(part) >= 0 and rec(part):
                    return True
        return False
    answer = rec(lengths)
    rec.cache_clear()
    return answer


@lru_cache(None)
def family_for(g, lengths):
    # Enumerate the supports which cannot be ruled out by one row deletion.
    full = (1 << len(g)) - 1
    kept = []
    for mask in range(full, 0, -1):
        for x in indices(mask):
            if sufficient(drop(g, x), counts_after(g, lengths, mask, x)):
                break
        else:
            kept.append(mask)
    return tuple(kept)


@lru_cache(None)
def sufficient(g, lengths):
    """A positive answer certifies *all* boards of these row sizes."""
    n = len(g)
    if not n:
        return True
    if min(lengths) <= 0:
        return False
    for i, a in enumerate(lengths):
        if a >= n + size(g[i]):
            return sufficient(drop(g, i), lengths[:i] + lengths[i+1:])
    full = (1 << n) - 1
    if any(sufficient(drop(g, x), counts_after(g, lengths, full, x))
           for x in range(n)):
        return True
    if min(lengths) == max(lengths):
        return False  # the full support repeated realizes this vector
    return not realizable(lengths, family_for(g, lengths))


def boards(lengths, family):
    """All multisets of the kept supports, with the specified row sums."""
    @lru_cache(None)
    def rec(t, start):
        if max(t) == 0:
            return ((),)
        answers = []
        for p in range(start, len(family)):
            mask = family[p]
            rest = tuple(a - (mask >> j & 1) for j, a in enumerate(t))
            if min(rest) >= 0:
                answers.extend((mask,) + v for v in rec(rest, p))
        return tuple(answers)
    result = rec(lengths, 0)
    rec.cache_clear()
    return result


def transpose(masks, n):
    return tuple(sum(1 << j for j, row in enumerate(masks) if row >> i & 1)
                 for i in range(n))


@lru_cache(maxsize=32768)
def canonical(lists):
    columns = transpose(lists, union(lists).bit_length())
    return transpose(sorted(filter(None, columns)), len(lists))


def children(g, lists, x, c, save=-1):
    """Use c at x. Delete one additional name per neighbor except save."""
    rest = [row & ~(1 << c) for row in lists]
    neighbors = tuple(v for v in indices(g[x]) if v != save)
    options = [tuple(indices(rest[v])) or (c,) for v in neighbors]
    for losses in itertools.product(*options):
        updated = rest.copy()
        for v, a in zip(neighbors, losses):
            updated[v] &= ~(1 << a)
        updated.pop(x)
        yield canonical(tuple(updated))


@lru_cache(None)
def safe(g, lists):
    """Sufficient tests on a particular board, uniform over all matchings."""
    n = len(g)
    if not n:
        return True
    lengths = tuple(map(size, lists))
    if not min(lengths):
        return False
    for i, row in enumerate(g):
        if lengths[i] >= n + size(row):
            return safe(drop(g, i), canonical(lists[:i] + lists[i+1:]))
    if sufficient(g, lengths):
        return True
    columns = transpose(lists, union(lists).bit_length())
    family = family_for(g, lengths)
    if any(s and s not in family for s in columns):
        return True

    def all_safe(x, c, save=-1):
        small = drop(g, x)
        return all(safe(small, child) for child in children(g, lists, x, c, save))

    choices = sorted((size(s) + size(g[x]), x, c)
                     for c, s in enumerate(columns) for x in indices(s))
    for _, x, c in choices:
        if all_safe(x, c):
            return True
    # At most lengths[y] options at x can be matched on xy.
    for x, row in enumerate(g):
        for y in indices(row):
            if lengths[x] > lengths[y]:
                need = lengths[x] - lengths[y]
                for c in indices(lists[x]):
                    if not all_safe(x, c, y):
                        need -= 1
                        if need == 0:
                            break
                if need > 0:
                    return True
    return False


if hasattr(int, "bit_count"):
    bit_count = int.bit_count
else:
    def bit_count(value):
        return bin(value).count("1")


def obstruction(g, lists):
    """Does some set of edge matchings hit all injections? Also return work counts."""
    n = len(g)
    pairs = [(i, j, a, b) for i, j in edges(g)
             for a in indices(lists[i]) for b in indices(lists[j]) if a != b]
    lookup = {p: k for k, p in enumerate(pairs)}
    links = edges(g)
    rows = []
    for f in itertools.permutations(indices(union(lists)), n):
        if all(row >> c & 1 for row, c in zip(lists, f)):
            rows.append(sum(1 << lookup[i, j, f[i], f[j]] for i, j in links))
    cover = [0] * len(pairs)
    for r, mask in enumerate(rows):
        for p in indices(mask):
            cover[p] |= 1 << r
    incompatible = []
    for u, v, a, b in pairs:
        incompatible.append(sum(1 << p for p, (i, j, c, d) in enumerate(pairs)
                                if u == i and v == j and (a == c or b == d)))
    calls = 0

    def hit(todo, free):
        nonlocal calls
        calls += 1
        if not todo:
            return True
        # Any uncovered injection works. Look at up to 21 to shorten the tree.
        best = len(links) + 1
        for r in itertools.islice(indices(todo), 21):
            options = rows[r] & free
            count = bit_count(options)
            if count < best:
                choices, best = options, count
                if count <= 1:
                    break
        for p in sorted(indices(choices), key=lambda h: -bit_count(todo & cover[h])):
            if hit(todo & ~cover[p], free & ~incompatible[p]):
                return True
            free &= ~(1 << p)
        return False

    possible = hit((1 << len(rows)) - 1, (1 << len(pairs)) - 1)
    return possible, len(rows), calls


def final_cases(g, lists):
    if len(g) <= 5:
        return -1, -1, g, [lists]
    # Each remaining seven-row board has a least frequent name c
    # and a row x whose entire closed neighborhood lists c.
    c = min(indices(union(lists)), key=lambda a: sum(row >> a & 1 for row in lists))
    x = next((v for v, nbr in enumerate(g)
              if all(lists[u] >> c & 1 for u in indices(nbr | (1 << v)))), None)
    require(x is not None, "missing final deletion")
    h = drop(g, x)
    return x, c, h, sorted(set(children(g, lists, x, c)))


def check_shape(g, degree, details=None):
    n = len(g)
    require(n == 2 * degree + 1 and max(map(size, g)) <= degree, "wrong shape")
    lengths = tuple(n - degree + size(row) for row in g)
    family = family_for(g, lengths)
    patterns = boards(lengths, family)
    total = Counter(shapes=1, supports=len(family), patterns=len(patterns))
    for columns in patterns:
        lists = transpose(columns, n)
        require(tuple(map(size, lists)) == lengths, "row counts changed")
        total["q" + str(len(columns))] += 1
        if safe(g, canonical(lists)):
            continue
        total["hard"] += 1
        x, c, h, cases = final_cases(g, lists)
        stats = Counter()
        for board in cases:
            if n == 7 and safe(h, board):
                continue
            bad, count, calls = obstruction(h, board)
            require(not bad, ("blocking matchings", g, lists, x, c, board))
            stats.update(exact=1, injections=count, calls=calls)
        total.update(stats)
        if n == 7 and details is not None:
            details.append((g, lists, (x, c), len(cases), stats["exact"],
                            stats["injections"], stats["calls"]))
    return total


def census():
    results, details = {}, []
    for name, degree, g in shapes():
        results.setdefault(name, Counter()).update(check_shape(g, degree, details))
    check_census(results)
    report(results)
    check_details(details)
    return results


# The checks below cross-check the proof computations and their boundary cases.
def audit_source():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    forbidden = {"eval", "exec", "compile", "__import__"}
    for node in ast.walk(tree):
        require(not isinstance(node, (ast.Assert, ast.Div)), "unsafe arithmetic or check")
        if isinstance(node, ast.Constant):
            require(not isinstance(node.value, (float, complex)), "inexact literal")
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", None))
            require(name not in forbidden, "dynamic code")


def check_census(results):
    # (shapes, possible supports, patterns, unresolved, exact boards, injections, nodes)
    reference = {
        "edge+point":   (1, 1, 0, 0, 0, 0, 0),
        "P5":           (1, 1, 0, 0, 0, 0, 0),
        "C5":           (1, 1, 1, 1, 1, 120, 540),
        "C4+point":     (1, 2, 1, 0, 0, 0, 0),
        "C3+edge":      (1, 1, 0, 0, 0, 0, 0),
        "connected-6":  (1, 9, 1, 0, 0, 0, 0),
        "connected-7":  (9, 69, 27, 0, 0, 0, 0),
        "connected-8":  (19, 125, 30, 0, 0, 0, 0),
        "connected-9":  (15, 84, 16, 1, 1, 426, 52401),
        "connected-10": (4, 15, 4, 4, 5, 2112, 385917),
        "K4+P3":        (1, 20, 27, 3, 3, 654, 672),
        "K4+C3":        (1, 9, 2, 1, 2, 579, 12177),
        "prism+point":  (1, 8, 1, 0, 0, 0, 0),
        "K33+point":    (1, 10, 12, 1, 14, 3916, 22076),
    }
    keys = ("shapes", "supports", "patterns", "hard", "exact", "injections", "calls")
    require(set(results) == set(reference), "missing or additional shape group")
    for name, row in reference.items():
        require(tuple(results[name][k] for k in keys) == row, "table mismatch " + name)
    total = sum(results.values(), Counter())
    require(tuple(total["q" + str(q)] for q in range(3, 12)) ==
            (0, 0, 2, 0, 83, 28, 4, 3, 2), "name-union census")
    require(sum(total["q" + str(i)] for i in range(3, 12)) == total["patterns"],
            "unaccounted palette size")


def check_details(details):
    # Counts and masks for the seven-row cases after the sufficient tests.
    # These records are compared with the output, never used as search input.
    p = 127
    common = (63, p, p, p, p, p, p)
    path_part = (14, 13, 11, 7, 96, 16, 16)
    triangle_part = (14, 13, 11, 7, 96, 80, 48)
    bipartite = (42, 21, 42, 21, 42, 21, 0)
    reference = [
        ((6, 13, 19, 98, 100, 88, 56), common, (3, 6), 5, 1, 426, 90072),
        ((6, 25, 41, 70, 98, 84, 56), common, (3, 6), 5, 1, 426, 90602),
        ((6, 25, 97, 50, 74, 76, 52), common, (3, 6), 5, 2, 834, 128371),
        ((6, 25, 97, 98, 98, 28, 28), common, (3, 6), 5, 1, 426, 76872),
        ((24, 40, 48, 67, 69, 70, 56), (111, 95, 63, p, p, p, p),
         (1, 4), 5, 1, 426, 52401),
        (path_part, (p, p, p, p, 111, 31, 31), (0, 5), 37, 1, 228, 144),
        (path_part, (p, p, p, p, 119, 47, 31), (0, 6), 77, 1, 234, 198),
        (path_part, (p, p, p, p, 123, 103, 31), (0, 2), 54, 1, 192, 330),
        (triangle_part, (p, p, p, p, 111, 95, 63), (0, 4), 37, 2, 579, 12177),
        (bipartite, (p, p, p, p, p, p, 15), (0, 4), 21, 14, 3916, 22076),
    ]
    require(sorted(details) == sorted(reference), "terminal case table")
    print("Table 2. Graph, lists, (row, name), children, exact, injections, visits")
    for record in sorted(details, key=reference.index):
        print(*record)


def report(results):
    keys = ("shapes", "supports", "patterns", "hard", "exact", "injections", "calls")
    print("Table 1. Family graphs supports patterns left exact injections visits")
    total = sum(results.values(), Counter())
    for label, stats in list(results.items()) + [("Total", total)]:
        print(label, *(stats[key] for key in keys))
    print("Patterns by number of names", [(i, total["q" + str(i)]) for i in range(5, 12)])
    require(tuple(total[k] for k in keys) == (57, 355, 122, 11, 26, 7807, 473783),
            "total census")


def structural_checks():
    # Generate all labelled connected cubic components on four and six vertices.
    matches = Counter()
    for n in (4, 6):
        for choice in itertools.combinations(itertools.combinations(range(n), 2), 3*n//2):
            g = graph(n, choice)
            if all(size(row) == 3 for row in g) and connected(g):
                triangles = sum(size(g[u] & g[v]) for u, v in edges(g)) // 3
                matches[n, triangles] += 1
    require(matches == {(4, 4): 1, (6, 2): 60, (6, 0): 10}, "cubic components")
    # Independent check on rooting and isomorphism via labelled orbits.
    sevens, count = connected_sevens()
    require(count == (264, 144, 66) and len(sevens) == 48, "rooted census")
    labelled = Counter()
    for g in sevens:
        # All permutations in nondecreasing degree order have already been used.
        degrees = tuple(map(size, g))
        groups = [tuple(i for i, d in enumerate(degrees) if d == j) for j in (1, 2, 3)]
        aut = sum(relabel(g, sum(p, ())) == g for p in
                  itertools.product(*(itertools.permutations(b) for b in groups)))
        require(5040 % aut == 0, "orbit size")
        for i, j in edges(g):
            if degrees[i] == degrees[j] == 3:
                labelled[size(g[i] & g[j])] += 5040 // aut
    # Choose the unordered root edge, the first extra pair and the second pair.
    require([labelled[i] for i in range(3)] ==
            [21 * 10 * a * b for a, b in zip((3, 6, 1), count)], "root orbit totals")
    # The worked tree example in the support reduction.
    tree = graph(7, [(0, 4), (1, 5), (2, 5), (3, 6), (4, 6), (5, 6)])
    lengths = tuple(4 + size(row) for row in tree)
    family = family_for(tree, lengths)
    require(family == (127, 126, 125, 123, 121, 119, 111, 95, 63),
            "example supports")
    require(boards(lengths, family) == ((126, 126, 121, 121, 119, 119, 111),),
            "example pattern")
    # Every external loss at a neighbor in the induction costs at most one.
    for d in range(1, 4):
        m = 2*d + 1
        for inside in range(d+1):
            for gap in range(8):
                k = m + gap
                require(k - gap - (d - inside) == m - d + inside, "core bound")
                require(k - max(0, gap - 1) - d >= 1, "extra vertex bound")
                for n in range(1, 4*k+1):
                    s, z = divmod(n - 1, k)
                    t = z + 1
                    require(s*k + t == n and 1 <= t <= k, "remainder")
                    require((n+k-1)//k == s+1, "ceiling")


def feasible_assignment(g, lists, match, values, k, strong=True):
    n = len(g)
    if len(values) != n:
        return False
    if n == 0:
        return True
    if any(c < 0 or not (lists[i] >> c & 1) for i, c in enumerate(values)):
        return False
    if any((values[i], values[j]) in match.get((i, j), ()) for i, j in edges(g)):
        return False
    q, z = divmod(n-1, k)
    loads = list(Counter(values).values())
    return max(loads) <= q+1 and (not strong or loads.count(q+1) <= z+1)


def validate_match(g, lists, match):
    require(set(match) <= set(edges(g)), "match on a nonedge")
    for (u, v), pairs in match.items():
        require(all(len(pair) == 2 for pair in pairs), "invalid matching pair")
        for i, w in enumerate((u, v)):
            names = [p[i] for p in pairs]
            require(len(names) == len(set(names)), "repeated matching endpoint")
            require(all(c >= 0 and lists[w] >> c & 1 for c in names), "nonlisted node")


def lower_bound_examples():
    total = 0
    for d in range(1, 5):
        k = 2*d
        for n, e, image in (
                (d+1, list(itertools.combinations(range(d+1), 2)), [a ^ 1 for a in range(k)]),
                (k, [(u, v) for u in range(d) for v in range(d, k)],
                 [(a+1) % k for a in range(k)])):
            g = graph(n, e)
            lists = ((1 << k)-1,) * n
            match = {uv: tuple(enumerate(image)) for uv in e}
            validate_match(g, lists, match)
            for f in itertools.permutations(range(k), n):
                require(any(image[f[u]] == f[v] for u, v in e), "lower bound failed")
                total += 1
    require(total == 48172, "incomplete lower-bound test")
    print("Lower-bound injections", total)


def tiny_oracle():
    # All two-name lists from three names and all graphs through three vertices.
    # Enumerating all perfect matchings suffices because partial ones extend.
    checked = rejected = 0
    for n in range(1, 4):
        pairs = list(itertools.combinations(range(n), 2))
        for m in range(1 << len(pairs)):
            e = [pairs[i] for i in indices(m)]
            g = graph(n, e)
            for lists in itertools.product((3, 5, 6), repeat=n):
                names = tuple(tuple(indices(row)) for row in lists)
                injections = [v for v in itertools.product(*names) if len(set(v)) == n]
                bad = False
                for flags in itertools.product((0, 1), repeat=len(e)):
                    if all(any(names[i].index(v[i]) ^ names[j].index(v[j]) == flag
                               for (i, j), flag in zip(e, flags)) for v in injections):
                        bad = True
                        break
                answer, number, _ = obstruction(g, lists)
                require((answer, number) == (bad, len(injections)), "oracle disagreement")
                if bad:
                    rejected += 1
                    require(not safe(g, canonical(lists)), "false fixed-board certificate")
                    require(not sufficient(g, (2,)*n), "false size certificate")
                checked += 1
    print("Independent tiny oracle", checked, rejected)
    require((checked, rejected) == (237, 159), "incomplete oracle")


def expect_rejection(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError("corruption accepted")


def negative_controls(results):
    g = graph(3, [(0, 1)])
    lists = (7, 7, 7)
    expect_rejection(validate_match, g, lists, {(0, 1): [(1, 0), (1, 2)]})
    expect_rejection(validate_match, g, lists, {(0, 1): [(0, 2), (1, 2)]})
    expect_rejection(validate_match, g, lists, {(1, 2): [(0, 1)]})
    expect_rejection(validate_match, g, lists, {(0, 1): [(0, 3)]})
    # A legal witness, then a matched pair, a duplicate and an unavailable name.
    match = {(0, 1): [(0, 2)]}
    validate_match(g, lists, match)
    require(feasible_assignment(g, lists, match, (0, 1, 2), 3), "positive witness")
    for values in ((0, 2, 1), (0, 1, 1), (0, 1, 3)):
        require(not feasible_assignment(g, lists, match, values, 3), "invalid witness")
    c4 = graph(4, cycle(0, 4))
    example = (0, 1, 0, 1)
    require(feasible_assignment(c4, (7,)*4, {}, example, 3, False) and
            not feasible_assignment(c4, (7,)*4, {}, example, 3), "strong quota ignored")
    # A five-vertex star violates the degree bound in the local lemma.
    expect_rejection(check_shape, graph(5, [(0, i) for i in range(1, 5)]), 2)
    corrupted = {k: v.copy() for k, v in results.items()}
    corrupted["connected-10"]["exact"] -= 1
    expect_rejection(check_census, corrupted)
    # Decreasing the third list to one name can force the edge to use a forbidden pair.
    require(obstruction(g, (7, 7, 1))[0], "weakened size hypothesis accepted")
    # A connected seven-row tree with *nonadjacent* branch vertices.
    tree = graph(7, [(0, 5), (1, 5), (2, 6), (3, 6), (4, 5), (4, 6)])
    rows = (124, 124, 124, 124, 125, 127, 127)
    pairs = {(0, 5): [(2, 0), (6, 1)], (1, 5): [(2, 0), (6, 1)],
             (2, 6): [(2, 1), (6, 0)], (3, 6): [(2, 1), (6, 0)],
             (4, 5): [(0, 1), (2, 0)], (4, 6): [(0, 1), (6, 0)]}
    validate_match(tree, rows, pairs)
    require(all(not feasible_assignment(tree, rows, pairs, f, 7)
                for f in itertools.permutations(range(7))), "wrong tree test")
    require(not safe(tree, canonical(rows)), "false tree certificate")
    print("Semantic negative controls", 12)


def coefficient_checks():
    # Each vector gives the coefficients of a linear form in independent
    # nonnegative quantities 1, D-1, k-30D, r, d-(10D-r).
    def add(*vectors):
        return tuple(map(sum, zip(*vectors)))

    def mul(n, v):
        return tuple(n*x for x in v)

    def nonnegative(v):
        require(min(v) >= 0, "linear certificate")

    one, offset, extra, r, surplus = tuple(
        tuple(int(i == j) for i in range(5)) for j in range(5))
    d = add(one, offset)
    k = add(mul(30, d), extra)
    n = add(k, mul(-1, d), one)
    limit = mul(10, d)
    nonnegative(add(k, mul(-3, limit)))
    nonnegative(add(n, mul(-1, limit), mul(-1, one)))
    nonnegative(add(mul(29, add(n, mul(-1, limit))), mul(-19, n)))
    require(29*3 <= 19*5, "rare-name ratio")
    # Three times the bounds for h, p_y and the last insertion.
    three_h = add(mul(3, one), mul(5, offset))
    nonnegative(add(mul(5, d), mul(-1, three_h)))
    nonnegative(add(mul(8, d), mul(-3, d), mul(-5, offset), mul(-1, one)))
    nonnegative(add(mul(8, d), mul(-3, d), mul(-1, three_h)))
    nonnegative(add(mul(3, limit), mul(-8, d), mul(-1, one)))
    # Three times the switch slack using the lower bound on the row size.
    support = add(limit, mul(-1, r), surplus)
    slack = add(mul(-8, d), mul(3, r), mul(2, support), mul(-12, d))
    require(slack == add(r, mul(2, surplus)), "switch identity")
    nonnegative(slack)
    # Divide BQ-d_a D = Q^2 by D and substitute Q=3D.
    three_b = add(mul(9, d), support)
    require(add(three_b, mul(-1, support)) == mul(9, d), "restoration")
    for degree in range(1, 51):
        for gap in (0, 1, degree, 10*degree):
            k0 = 30*degree + gap
            n0 = k0-degree+1
            u0 = n0*(degree-1)//(n0-10*degree)
            require(19*u0 <= 29*(degree-1), "missing names")
            for removed in range(degree):
                for h0 in {0, 1, removed, u0+1}:
                    b = max(0, h0-removed)
                    require(k0-h0+b >= k0-removed, "slot count")
                    require(3*(b+removed+degree) <= 8*degree, "reserved choices")
                for a in (10*degree-removed, k0-removed):
                    row = k0 - (8*degree-1)//3
                    require(3*(row-k0+removed+a-degree) >= 9*degree+a, "switch")
                    q = 3*degree
                    triple_b = 3*q+a
                    require(triple_b*q-3*a*degree == 3*q*q, "restoring constraints")
    print("Linear inequalities verified by coefficients and integer boundary cases")


def capped_value(groups, limit):
    return sum(min(size(union(b)), 2*limit) for b in groups)


def grouping_checks():
    # Six rows. All multisets of six size-two supports with every
    # row occurring twice, plus three-group and singleton examples.
    pairs = [sum(1 << i for i in p) for p in itertools.combinations(range(6), 2)]
    samples = [(c, 2) for c in itertools.combinations_with_replacement(pairs, 6)
               if all(sum(s >> i & 1 for s in c) == 2 for i in range(6))]
    samples += [((3, 12, 48, 5, 10, 48, 9, 6, 48), 3),
                ((1, 2, 4, 8, 16, 32), 1)]
    examined = 0
    for names, h in samples:
        require(all(sum(s >> i & 1 for s in names) >= h for i in range(6)), "coverage")
        for allocation in itertools.product(range(h), repeat=len(names)):
            groups = [[] for _ in range(h)]
            for x, slot in zip(names, allocation):
                groups[slot].append(x)
            supports = [union(b) for b in groups]
            if min(map(size, supports)) >= 2:
                continue
            target = min(range(h), key=lambda i: size(supports[i]))
            gains = 0
            value = capped_value(groups, 2)
            improved = False
            for i, donor in enumerate(groups):
                if i == target:
                    continue
                loss = 0
                for j, x in enumerate(donor):
                    gain = size(x & ~supports[target])
                    gains += gain
                    cost = min(4, size(supports[i])) - min(4, size(union(donor[:j]+donor[j+1:])))
                    loss += cost
                    if gain > cost:
                        moved = [b.copy() for b in groups]
                        moved[target].append(moved[i].pop(j))
                        require(capped_value(moved, 2) == value+gain-cost, "move value")
                        improved = True
                require(loss <= 4, "donor loss")
            require(gains >= h*(6-size(supports[target])) and improved, "potential")
            examined += 1
    require((len(samples), examined) == (132, 1793), "grouping census")
    print("Grouping systems and deficient allocations", len(samples), examined)


def exchange_checks():
    # Model one exterior neighbor per row by optional prior deletions.
    # Test the exchange lemma for all three-row boards on four names with one such loss per row.
    small = (7, 11, 13, 14)
    failures = exchanges = 0
    for lists in itertools.product(small, repeat=3):
        for losses in itertools.product(*(tuple(indices(v)) for v in lists)):
            live = tuple(v & ~(1 << a) for v, a in zip(lists, losses))
            if any(len(set(x)) == 3 for x in itertools.product(*(indices(v) for v in live))):
                continue
            failures += 1
            for x in range(3):
                y, z = (v for v in range(3) if v != x)
                for a, b in itertools.product(indices(live[y]), indices(live[z])):
                    if a == b:
                        continue
                    used = (1 << a) | (1 << b)
                    require(live[x] & ~used == 0, "vacancy not maximal")
                    for c, holder in ((a, y), (b, z)):
                        if live[x] >> c & 1:
                            require(size(lists[holder] & ~used) <= 1, "holder exchange")
                            exchanges += 1
                    require(all(size(row & ~used) <= 1 for row in lists), "common set")
    require((failures, exchanges) == (48, 576), "exchange census")
    print("Failed extensions and holder exchanges", failures, exchanges)


def validate_switch_match(slots, constraints):
    endpoints = set()
    for i, a, j, b in constraints:
        require(0 <= i < len(slots) and 0 <= j < len(slots) and i != j, "invalid edge")
        require(a in slots[i] and b in slots[j], "unavailable slot")
        # A slot at i can have one mate for each neighbor j.
        for endpoint in ((i, j, a), (j, i, b)):
            require(endpoint not in endpoints, "nonmatching data")
            endpoints.add(endpoint)


def validator_checks():
    g = graph(2, [(0, 1)])
    for pair in ((0,), (0, 1, 0)):
        expect_rejection(validate_match, g, (3, 3), {(0, 1): [pair]})
    slots = ((0, 1),) * 3
    validate_switch_match(slots, [(0, 0, 1, 1), (0, 0, 2, 1)])
    for conflict in ((0, 0, 1, 0), (0, 1, 1, 1), (1, 1, 0, 0)):
        expect_rejection(validate_switch_match, slots, [(0, 0, 1, 1), conflict])


def switch_checks():
    # Slot labels are global. The two blocks use separate ranges.
    systems = [
        ((0,)*6, [tuple(range(6))]*6,
         [(0, a, 1, (a+1) % 6) for a in range(6)] + [(2, 0, 3, 3)]),
        ((0, 0, 1, 1), [tuple(range(b, b+6)) for b in (0, 1, 10, 11)],
         [(0, a, 2, a+10) for a in range(4)] + [(1, 1, 3, 14), (1, 2, 3, 11)]),
    ]
    totals = Counter()
    for blocks, slots, constraints in systems:
        validate_switch_match(slots, constraints)
        states = [f for f in itertools.product(*slots) if len(set(f)) == len(f)]
        require(states, "no initial injections")
        used = {(x, a) for x, row in enumerate(slots) for a in row}
        origins = {a: [x for x, row in enumerate(slots) if a in row] for _, a in used}
        for x, a in used:
            d = len(origins[a])
            require(3*(len(slots[x])-blocks.count(blocks[x])+d-1) >= 9+d, "hypothesis")
        violation = [sum(1 << h for h, (x, a, y, b) in enumerate(constraints)
                         if f[x] == a and f[y] == b) for f in states]
        incidence = {a: sum(1 << h for h, (_, c, _, e) in enumerate(constraints)
                            if a == c or a == e) for a in origins}
        for s in range(1 << len(constraints)):
            allowed = [r for r, v in enumerate(violation) if not s & v]
            require(allowed, "empty switch family")
            marginal = Counter((x, a) for r in allowed for x, a in enumerate(states[r]))
            require(3*max(marginal.values()) <= len(allowed), "switch marginal")
            totals["families"] += 1
            for a, incident in incidence.items():
                if incident & s:
                    d = len(origins[a])
                    reduced = s & ~incident
                    before = [r for r, v in enumerate(violation) if not reduced & v]
                    require((9+d)*len(allowed) >= 9*len(before), "restoration")
                    for h in indices(incident & s):
                        x, c, z, b = constraints[h]
                        if a == b:
                            x, c, z, b = z, b, x, c
                        both = sum(states[r][x] == a and states[r][z] == b for r in before)
                        pinned = sum(states[r][z] == b for r in before)
                        require((9+d)*both <= 3*pinned, "pinned switch")
                        totals["pins"] += 1
                else:
                    for x in origins[a]:
                        require((9+len(origins[a]))*marginal[x, a] <= 3*len(allowed),
                                "free switch")
    require((totals["families"], totals["pins"]) == (192, 1280), "switch census")
    print("Switch families and pinned counts", totals["families"], totals["pins"])


# Binary covers and quota boundaries.
def shifted(d, jump):
    # Every injection uses the entire palette. Only the left set matters.
    k = 2 * d
    return all(any((a + jump) % k not in left for a in left)
               for left in itertools.combinations(range(k), d))


def criterion(parts):
    odd = sorted((m for m in parts if m % 2), reverse=True)
    r = len(odd)
    p = sum(parts) % 2
    e = max((m for m in parts if not m % 2), default=0)
    return e <= r + p and all(m <= r - i + p + int(i % 2 == 0)
                               for i, m in enumerate(odd, 1))


def partitions(n, upper):
    if n == 0:
        yield ()
    for i in range(min(n, upper), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


def plain_forest():
    require(feasible_assignment((), (), {}, (), 2), "empty assignment rejected")
    require(not feasible_assignment((), (), {}, (0,), 2), "extra assignment accepted")
    total = vectors = 0
    for n in range(17):
        for parts in partitions(n, n):
            total += 1
            ok = True
            for weights in itertools.product(*(range(m % 2, m + 1, 2) for m in parts)):
                vectors += 1
                diffs = {0}
                for m in weights:
                    diffs = {z + sign * m for z in diffs for sign in (-1, 1)}
                if min(map(abs, diffs)) > n % 2:
                    ok = False
            require(criterion(parts) == ok, "forest criterion on plain covers")
    require((total, vectors) == (915, 19851), "component census")
    print("Plain forests", total, "order partitions and", vectors, "magnitude vectors")


def compositions(n):
    if not n:
        yield ()
    for i in range(1, n + 1):
        for rest in compositions(n - i):
            yield (i,) + rest


def paired_forest():
    # On each tree its two propagated colorings give an ordered pair of
    # distinct names at each vertex. Any such data occur on a path.
    pairs = tuple(itertools.permutations(range(3), 2))
    count = 0
    for n in range(1, 6):
        for parts in compositions(n):
            if not criterion(parts):
                continue
            offsets = sorted(((sum(parts[:j]), m) for j, m in enumerate(parts)),
                             key=lambda item: (item[1] % 2, -item[1]))
            for data in itertools.product(pairs, repeat=n):
                loads = [0, 0, 0]
                used = 0
                odd_left = sum(m % 2 for m in parts)
                for offset, m in offsets:
                    rows = data[offset:offset + m]
                    c = max(range(3), key=loads.__getitem__)
                    side = 0
                    if 2 * loads[c] > used:
                        side = int(sum(a == c for a, b in rows) > sum(b == c for a, b in rows))
                    for pair in rows:
                        loads[pair[side]] += 1
                    used += m
                    require(sum(loads) == used, "lost vertex")
                    odd_left -= m % 2
                    require(2 * max(loads) - used <= odd_left + n % 2,
                            "intermediate excess bound")
                require(2 * max(loads) <= n + n % 2, "propagated orientations")
                count += 1
    require(count == 91410, "ordered binary census")
    print("Three-name binary choices on admissible ordered forests", count)


def admissible(k, names, strong=True):
    n = len(names)
    if n == 0:
        return True
    cap = (n + k - 1) // k
    remainder = n - k * (cap - 1)
    loads = [names.count(c) for c in set(names)]
    return max(loads) <= cap and (not strong or loads.count(cap) <= remainder)


def quota_boundaries():
    count = 0
    for k in range(1, 6):
        # Represent blocks by subsets, since their internal order is irrelevant.
        K = tuple(range(k + 1))
        for s in range(1, 4):
            for t in range(1, k + 1):
                full = tuple(itertools.combinations(K, k))
                last = tuple(itertools.combinations(K, t))
                families = (full,) * (s - 1) + (last,)
                for rows in itertools.product(*families):
                    require(admissible(k, sum(rows, ())), "block restriction")
                    count += 1
    require(all(shifted(d, 1) for d in range(1, 10)), "successor obstruction")
    require(count == 3982, "quota census")
    print("Block quota patterns", count, "and successor covers for D from 1 through 9")


def binary_controls():
    require(not criterion((4, 1, 1)), "oversized even tree")
    require(not criterion((3, 3, 3)), "odd prefix of length three")
    require(criterion((3, 3, 1)), "admissible even-index case")
    require(not all(m <= 3 - j + 1 for j, m in enumerate((3, 3, 1), 1)),
            "missing parity term did not change the test")
    require(not admissible(3, (0, 0, 0, 1, 2, 3)), "excess at a multiple of k")
    require(not shifted(3, 0) and not shifted(4, 2), "incorrect shift obstruction")
    for n in range(3, 9):
        # Force equality along the path and inequality on its closing edge.
        g = graph(n, cycle(0, n))
        match = {uv: ((1, 0), (0, 1)) for uv in path(0, n)}
        match[0, n-1] = ((0, 0), (1, 1))
        validate_match(g, (3,)*n, match)
        require(all(any((f[i], f[j]) in pairs for (i, j), pairs in match.items())
                    for f in itertools.product(range(2), repeat=n)), "cycle witness")
    print("Binary parity, cycle and quota controls passed")


def forest_key(g):
    """Encode each tree by its least rooted code, then sort the components."""
    def branch(v, parent):
        return tuple(sorted(branch(u, v) for u in indices(g[v]) if u != parent))

    unseen = (1 << len(g)) - 1
    components = []
    while unseen:
        component = unseen & -unseen
        while True:
            larger = component | union(g[i] for i in indices(component))
            if larger == component:
                break
            component = larger
        components.append(min(branch(v, -1) for v in indices(component)))
        unseen &= ~component
    return tuple(sorted(components))


def forests(n, degree):
    # Every forest loses an isolated vertex or a leaf. Reverse this operation.
    layer = {(): ()}
    for v in range(n):
        following = {}
        for g in layer.values():
            new = g + (0,)
            following[forest_key(new)] = new
            for u in range(v):
                if size(g[u]) < degree:
                    new = graph(v + 1, edges(g) + [(u, v)])
                    following[forest_key(new)] = new
        layer = following
    return layer.values()


def barrier_pairs(g, degree):
    """Input rows are in decreasing degree order. Names start at zero."""
    k, h = len(g), degree - 1
    d = tuple(map(size, g))
    extra = [d[i] - (degree - i) for i in range(h)]
    pairs = {}

    def forbid(i, a, j, b):
        if i > j:
            i, a, j, b = j, b, i, a
        pairs.setdefault((i, j), []).append((a, b))

    def top(i):
        return k - 1 - i

    def forced_neighbor(i, fixed):
        j = next((v for v in fixed if g[i] >> v & 1), None)
        require(j is not None, "no forced neighbor")
        return j

    if min(extra) < 0:
        return "deficit", pairs
    q = sum(extra)
    inner = sum(j < h for i, j in edges(g))
    outer = sum(i >= h for i, j in edges(g))
    require(q + h - 1 - inner + outer ==
            len(edges(g)) - degree*(degree-1)//2 - 1 <= 1, "surplus identity")
    if q == 1:
        j = extra.index(1)
        require(j > 0 and d[j-1] == d[j] and max(d[h:]) <= 1, "tied degrees")
        if g[j-1] >> j & 1:
            forbid(j-1, top(j-1), j, top(j))
            forbid(j-1, top(j), j, top(j-1))
            return "adjacent tie", pairs
        fixed = sorted(set(range(h)) - {j-1, j})
        for v in (j-1, j):
            u = forced_neighbor(v, fixed)
            forbid(v, top(j), u, top(u))
        return "nonadjacent tie", pairs

    require(q == 0, "unexpected surplus")
    for i, j in edges(g):
        if j < h-1:
            forbid(i, top(i), j, top(j))
            return "forced edge", pairs
    for v in range(h-1, k):
        if d[v] == 2:
            u = forced_neighbor(v, range(h-1))
            forbid(v, top(h-1), u, top(u))
    return "forced neighbors", pairs


def has_extension(g, lists, match):
    """Independent search in decreasing name order, with no degree tests."""
    k = len(g)
    assigned = [-1]*k

    def search(a):
        if a < 0:
            return True
        for x in range(k):
            if assigned[x] >= 0 or not (lists[x] >> a & 1):
                continue
            assigned[x] = a
            if not any((assigned[i], assigned[j]) in pairs
                       for (i, j), pairs in match.items()) and search(a - 1):
                return True
            assigned[x] = -1
        return False

    return search(k - 1)


def barrier_checks():
    counts = Counter()
    for forest in forests(9, 4):
        order = sorted(range(9), key=lambda v: -size(forest[v]))
        g = relabel(forest, order)
        lists = tuple((1 << (5 + size(row))) - 1 for row in g)
        case, match = barrier_pairs(g, 4)
        validate_match(g, lists, match)
        require(has_extension(g, lists, {}) == (case != "deficit"),
                "prefix lists without internal constraints")
        require(not has_extension(g, lists, match), "exterior obstruction failed")
        counts[case] += 1
    expected = {"deficit": 114, "adjacent tie": 2, "nonadjacent tie": 2,
                "forced edge": 7, "forced neighbors": 4}
    require(counts == expected and sum(counts.values()) == 129, "forest census")
    print("Nine-vertex forests of maximum degree at most four", sum(counts.values()))
    print("Obstructions", sorted(counts.items()))


def main():
    audit_source()
    validator_checks()
    structural_checks()
    tiny_oracle()
    lower_bound_examples()
    results = census()
    negative_controls(results)
    coefficient_checks()
    grouping_checks()
    exchange_checks()
    switch_checks()
    quota_boundaries()
    plain_forest()
    paired_forest()
    binary_controls()
    barrier_checks()
    print("PASS")


if __name__ == "__main__":
    main()
