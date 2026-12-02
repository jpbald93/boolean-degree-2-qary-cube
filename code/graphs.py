import numpy as np, itertools
from collections import Counter
from build import extend
from search_lib import relmask
B3 = np.load("B3.npy"); D3 = np.load("D3.npy")
B4 = np.unique(extend(B3, D3), axis=0); r4 = relmask(B4, 4)
F = B4[r4 == 15].reshape((-1, 3, 3, 3, 3)).astype(np.float64)   # axis 1+k <-> coordinate 3-k
def I_minus_E(A, ax): return A - A.mean(axis=ax, keepdims=True)
cnt = Counter(); examples = {}
for idx in range(len(F)):
    A = F[idx]; edges = []
    for i, j in itertools.combinations(range(4), 2):
        B = I_minus_E(I_minus_E(A, 3 - i), 3 - j)
        if np.abs(B).max() > 1e-9: edges.append((i, j))
    degs = tuple(sorted(Counter(v for e in edges for v in e).get(v, 0) for v in range(4)))
    key = (len(edges), degs); cnt[key] += 1; examples.setdefault(key, idx)
for k, v in sorted(cnt.items()): print("edges", k[0], "degree sequence", k[1], ":", v)
np.save("B4_all_rel.npy", B4[r4 == 15])
