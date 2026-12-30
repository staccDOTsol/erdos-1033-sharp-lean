"""Independent integer replay of the explicit scale-one Erdős 1033 witnesses."""

from collections import Counter, namedtuple
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
Params = namedtuple("Params", "k p h q a b m z")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def literal(source, pattern, name):
    """Read only the reviewed literal forms, failing on missing or duplicate matches."""
    matches = list(re.finditer(pattern, source, re.MULTILINE))
    require(len(matches) == 1, f"expected one {name}, found {len(matches)}")
    return tuple(map(int, matches[0].groups()))


def constants(source, *names):
    return tuple(literal(source, rf"^def {name} : Nat := ([0-9]+)$", name)[0] for name in names)


def best(source, kind):
    fields = "".join(rf"  {field} := ([0-9]+)\n" for field in Params._fields)
    pattern = rf"^def best : {re.escape(kind)} where\n{fields}  pk := by decide\n  qh := by decide$"
    return Params(*literal(source, pattern, "best"))


def decimal(value, digits):
    whole, remainder = divmod(value, 10**digits)
    return f"{whole}.{remainder:0{digits}d}"


def enclosure(left, right, digits):
    """The displayed intervals here must be exactly one decimal unit wide."""
    unit = 10**digits
    lower = (left * unit) // 1
    upper = -((-right * unit) // 1)
    require(0 < left <= right and upper == lower + 1, "invalid enclosure")
    return f"[{decimal(lower, digits)}, {decimal(upper, digits)}]"


def report(path, numbers, ratios):
    text = (ROOT / path).read_text(encoding="utf-8")
    for label, expected in numbers.items():
        actual, = literal(text, rf"^{re.escape(label)} += ([0-9]+)$", label)
        require(actual == expected, f"{path} incorrect {label}")
    for ratio, digits in ratios:
        require(text.count(enclosure(ratio, ratio, digits)) == 1,
                f"{path} incorrect {digits}-place enclosure")
    return text


def comparison(cap, n):
    """Enclose sqrt(12)-2 by integer squaring before any display rounding."""
    scale = 10**30
    root = isqrt(12*scale**2)
    require(root**2 < 12*scale**2 < (root+1)**2, "square-root enclosure")
    lo = Fraction(root, scale) - 2
    hi = Fraction(root+1, scale) - 2
    require(n > 0, "nonpositive graph order")
    ratio = Fraction(cap, n)
    prior = Fraction(1827, 1248)
    require(0 < ratio < prior < lo < hi, "ratio ordering or nonpositive gap")

    def show(label, left, right):
        print(label, enclosure(left, right, 12))

    show("threshold", lo, hi)
    show("sharp_ratio", ratio, ratio)
    show("prior_ratio", prior, prior)
    show("sharp_gap", lo-ratio, hi-ratio)
    show("prior_gap", lo-prior, hi-prior)
    # The prior gap is positive at both endpoints, so use the larger
    # denominator for the lower bound and the smaller one for the upper.
    show("gap_ratio", (lo-ratio)/(hi-prior), (hi-ratio)/(lo-prior))


def sharp():
    source = (ROOT / "Erdos1033Sharp.lean").read_text(encoding="utf-8")
    groups = "A"*7 + "B"*7 + "M"*13 + "Z"

    def table(name):
        rows = "".join(rf"\n  \| {tag} => ([0-9]+)" for tag in "012_")
        pattern = rf"^def {name} \(i : Nat\) : Nat :=\n  match grp i with{rows}$"
        values = dict(zip("ABMZ", literal(source, pattern, name)))
        require(min(values.values()) > 0, f"invalid {name}")
        return [values[g] for g in groups]

    weights = table("w")
    vertices = range(28)
    degrees = [0] * len(vertices)
    adj = set()
    edges = pairs = 0
    for i, j in combinations(vertices, 2):
        pairs += 1
        pair = groups[i] + groups[j]
        if (pair in ("AM", "AZ", "BZ") or (pair == "AB" and (j-i) % 7 < 3)
                or (pair == "MM" and j-i in (1, 12))):
            adj.add((i, j))
            degrees[i] += weights[j]
            degrees[j] += weights[i]
            edges += weights[i] * weights[j]
    require(pairs == 378 and len(adj) == 139, "base pair count")
    require(degrees == table("Dtab"), "base weighted degrees")
    n = sum(weights)
    require(n == 9358 and 2*edges == 43786090 and 4*edges > n*n, "base totals")
    triangles = Counter()
    triples = cap = 0
    for i, j, k in combinations(vertices, 3):
        triples += 1
        if (i, j) in adj and (i, k) in adj and (j, k) in adj:
            triangles[groups[i] + groups[j] + groups[k]] += 1
            total = degrees[i] + degrees[j] + degrees[k]
            require(total == 13699, "base triangle sum")
            cap = max(cap, total)
    require(triples == 3276 and triangles == {"ABZ": 21, "AMM": 91}, "base triangle count")
    require(cap*1248 < 1827*n, "base ratio")
    require((100000*(cap + 2*n) + 22*n)**2 < 12*(100000*n)**2, "base margin")
    print(f"sharp rows={len(degrees)} pairs={pairs} triples={triples}"
          f" ABZ={triangles['ABZ']} AMM={triangles['AMM']}"
          f" N={n} E={edges} T={cap} excess={4*edges - n*n}")
    comparison(cap, n)


def blocks(name, params, n, e, t, excess, face=None):
    """Count each block pair by full residue periods, then witness every triangle type."""
    k, p, h, q, a, b, m, z = params
    require(min(params) > 0 and min(n, e, t, excess) > 0, f"{name} nonpositive input")
    if face is None:
        sizes = dict(A=k*a, B=k*b, L=h*m, R=h*m, Z=z)
        middle = "LR"
        widths = {"LR": q}
    else:
        sizes = dict(L=4*h*m, R=5*h*m, U=6*h*m, V=3*h*m, A=k*a, B=k*b, Z=z)
        middle = "LRUV"
        widths = {"LR": 18*q, "LU": 5*q, "RU": 8*q, "UV": 20*q}
    windows = {pair: (h, width) for pair, width in widths.items()}
    windows["AB"] = (k, p)
    windows.update({"A" + g: (1, 1) for g in middle + "Z"})
    windows["BZ"] = (1, 1)

    # Each part has at most one nontrivial incident period. Choosing a global
    # index divisible by it simultaneously realizes all supported edges.
    vertex = {}
    start = 0
    for g, size in sizes.items():
        period = h if g in middle else k if g in "AB" else 1
        vertex[g] = start + (-start) % period
        start += size
        require(vertex[g] < start, f"{name} witness outside {g}")
    require(start == n, f"{name} order")
    degree = dict.fromkeys(sizes, 0)
    # A whole period sees each residue once, for every opposite vertex.
    # Missing pairs have no edges and contribute zero.
    edges = 0
    for (u, v), (period, width) in windows.items():
        require(0 < width <= period and sizes[u] % period == sizes[v] % period == 0,
                f"{name} invalid window {u}{v}")
        require((vertex[u] + vertex[v]) % period < width, f"{name} missing edge {u}{v}")
        degree[u] += sizes[v] // period * width
        degree[v] += sizes[u] // period * width
        edges += sizes[u] * (sizes[v] // period) * width
    expected = dict(A=sum(sizes[g] for g in middle) + p*b + z, B=p*a + z, Z=k*(a+b))
    expected.update(dict.fromkeys(middle, k*a + (120 if face is not None else 1)*q*m))
    require(degree == expected, f"{name} row degrees")
    require(2*edges == sum(degree[g]*sizes[g] for g in sizes), f"{name} degree sum")
    require(edges == e and 4*edges - n*n == excess, f"{name} edges or excess")

    # All parts are independent, so no triangle can use a repeated part.
    sums = {}
    triples = 0
    for i, j, l in combinations(sorted(sizes), 3):
        triples += 1
        if i+j in windows and i+l in windows and j+l in windows:
            sums[i+j+l] = degree[i] + degree[j] + degree[l]
    require((len(degree), len(windows), triples) ==
            ((5, 6, 10) if face is None else (7, 11, 35)), f"{name} coverage")
    target = {"ABZ": t, "ALR": t}
    if face is not None:
        require(0 < face < t, f"{name} smaller face")
        target.update(ALU=t, ARU=t, AUV=t, LRU=face)
    require(sums == target, f"{name} triangle types or sums")
    cliques = ["".join(group) for group in combinations(sorted(sizes), 4)
               if all(i+j in windows for i, j in combinations(group, 2))]
    require(cliques == ([] if face is None else ["ALRU"]), f"{name} four-cliques")
    print(f"{name} rows={len(degree)} triples={triples} types={len(sums)}"
          f" K4={len(cliques)} N={start} E={edges} T={max(sums.values())}"
          f" excess={4*edges - start**2}")


def five():
    source = (ROOT / "Erdos1033Next.lean").read_text(encoding="utf-8")
    ratios = []
    for name in ("compact", "one_extra_edge"):
        pattern = (rf"^theorem {name} :\n    ∃ G : Graph ([0-9]+), .*\n"
                   r"    .*G\.degree l = ([0-9]+)\) ∧\n    .* := by\n"
                   r"  let P : Pattern := ⟨" + r"([0-9]+),"*8 + r"by decide,by decide⟩$")
        n, t, *params = literal(source, pattern, name)
        require(9358*t < 13699*n, f"{name} comparison")
        blocks(name, Params(*params), n, n*n//4 + 1, t, 4)
        ratios.append((Fraction(t, n), 15))
    n, e, t, excess = constants(source, "N", "E", "T", "excess")
    blocks("five", best(source, "Pattern"), n, e, t, excess)
    lower, = literal(source, r"^    let L := ([0-9]+)$", "five-part lower endpoint")
    require(lower*n < 10**41*t < (lower+1)*n, "five-part interval")
    require((10**9*(t + 2*n) + 224388*n)**2 < 12*(10**9*n)**2, "five-part margin")
    gain = 13699*n - 9358*t
    require(gain > 0 and 3*n*n <= 7*10**42*excess, "five-part comparison or padding")
    ratios.extend([(Fraction(t, n), 44), (Fraction(gain, 9358*n), 16)])
    doc = report("NEXT_STEP_RESULT.md", {"N": n, "E": e, "T": t, "Δ": excess}, ratios)
    require(f"13699N − 9358T = {gain} > 0" in doc and
            f"{decimal(lower, 41)} ≤ μ ≤ T/N < {decimal(lower+1, 41)}" in doc,
            "five-part report comparison")
    print(f"five gain_numerator={gain}")


def seven():
    source = (ROOT / "Erdos1033NextV2.lean").read_text(encoding="utf-8")
    params = best(source, "Seven.Params")
    n, e, t, f, excess, cutoff, lower = constants(source, "N", "E", "T", "F", "excess", "cutoff", "lower")
    blocks("seven", params, n, e, t, excess, f)
    gap = cutoff*n - 10**42*t
    require(gap > 0 and (lower+1)*10**42 < cutoff*10**60, "seven-part cutoff")
    print(f"seven F={f} cutoff_numerator={gap}")

    collapsed = params._replace(h=9*params.h, q=120*params.q)
    blocks("collapsed", collapsed, n, e, t, excess)
    tighter = (r"^def tighter : Pattern where\n  k := best\.k\n  p := best\.p\n"
               r"  a := best\.a\n  b := best\.b\n  h := 9\*best\.h \+ ([0-9]+)\n"
               r"  q := 120\*best\.q - ([0-9]+)\n  m := 1\n  z := best\.z - ([0-9]+)\n"
               r"  pk := best\.pk\n  qh := by decide$")
    add, sub, saving = literal(source, tighter, "tighter")
    require(params.m == 1 and 2*add == 2*sub == saving == 60960, "five-part shift")
    shifted = collapsed._replace(h=collapsed.h + add, q=collapsed.q - sub, z=params.z - saving)
    # Z loses all its incidences to B on the removed vertices. A keeps
    # its total number of neighbors, and the middle product changes.
    e5 = e - params.k*params.b*saving + shifted.h*shifted.q - collapsed.h*collapsed.q
    blocks("tighter", shifted, n, e5, t-saving, 4*e5 - n*n)
    require(lower*n < 10**60*(t-saving) < 10**60*t < (lower+1)*n, "60-place interval")
    require(n == 10**66+4 and 3*n*n <= 11*10**61*excess, "seven-part order or padding")
    numbers = {"N": n, "T": t, "F": f, "E": e, "4E − N²": excess, "4E₅ − N²": 4*e5-n*n,
               "CN − 10^42 T": gap, **params._asdict()}
    doc = report("NEXT_STEP_RESULT_V2.md", numbers,
                 [(Fraction(t, n), 72), (Fraction(t-saving, n), 66)])
    bracket = (f"{decimal(lower, 60)}\n    ≤ μ₅ ≤ (T − 60960)/N < T/N <\n"
               f"{decimal(lower+1, 60)}\n    < {decimal(cutoff, 42)}")
    require(bracket in doc and f"C = {cutoff}" in doc, "seven-part report comparison")


if __name__ == "__main__":
    require(len(sys.argv) == 1, "usage: python3 -I -B ci/replay.py")
    sharp()
    five()
    seven()
