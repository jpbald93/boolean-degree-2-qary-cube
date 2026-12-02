# Same independent method as interp.py, with triangle-first pair order and chunked depth-first processing.
import itertools, sys, time, numpy as np
q, n = int(sys.argv[1]), int(sys.argv[2]); CH = 200000
P = list(itertools.product(range(q), repeat=n))
supp = lambda p: frozenset(k for k, v in enumerate(p) if v)
low = [p for p in P if len(supp(p)) <= 1]
pairs = [(i, j) for j in range(n) for i in range(j)]          # (0,1),(0,2),(1,2),(0,3),(1,3),(2,3),...
col = {p: k for k, p in enumerate(low)}; ncol = len(low)
def restrict(x, T): return tuple(v if i in T else 0 for i, v in enumerate(x))
stages = []; done = set(); doneU = set()
for (i, j) in pairs:
    free = [p for p in P if supp(p) == {i, j}]
    fc = list(range(ncol, ncol + len(free)))
    for p in free: col[p] = ncol; ncol += 1
    done.add((i, j)); forced = []
    for size in range(3, n + 1):
        for U in itertools.combinations(range(n), size):
            if U in doneU or not all(pr in done for pr in itertools.combinations(U, 2)): continue
            doneU.add(U)
            for vals in itertools.product(range(1, q), repeat=size):
                x = [0] * n
                for u, v in zip(U, vals): x[u] = v
                x = tuple(x)
                terms = [((-1) ** (size - r + 1), col[restrict(x, T)]) for r in range(size) for T in itertools.combinations(U, r)]
                forced.append((x, terms)); col[x] = ncol; ncol += 1
    stages.append((len(free), forced))
out = []
def run(rows, k):
    if k == len(stages): out.append(rows); return
    nf, forced = stages[k]
    new = np.array(list(itertools.product((0, 1), repeat=nf)), dtype=np.int8)
    R = np.hstack([np.repeat(rows, len(new), axis=0), np.tile(new, (len(rows), 1))])
    for x, terms in forced:
        acc = np.zeros(len(R), dtype=np.int16)
        for s, c in terms: acc += s * R[:, c]
        keep = (acc == 0) | (acc == 1); R = np.hstack([R[keep], acc[keep, None].astype(np.int8)])
    for a in range(0, len(R), CH): run(R[a:a + CH], k + 1)
t = time.time()
base = np.array(list(itertools.product((0, 1), repeat=len(low))), dtype=np.int8)
for a in range(0, len(base), 256): run(base[a:a + 256], 0)
rows = np.vstack(out); order = np.array([col[p] for p in P])
F = rows[:, order].reshape((len(rows),) + (q,) * n)
rel = np.zeros(len(rows), dtype=np.int64)
for i in range(n): rel += np.any((F != np.roll(F, 1, axis=1 + i)).reshape(len(rows), -1), axis=1)
print(f"q={q} n={n}: |B_n| = {len(rows)}, relevant-count distribution = {np.bincount(rel, minlength=n+1).tolist()}  ({time.time()-t:.1f}s)")
