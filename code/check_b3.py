# Independent count of Boolean functions on Z_3^3 of degree <= 2, by meet-in-the-middle on the
# linear condition  prod_i (I - E_i) f = 0  (top Efron-Stein component vanishes).
import numpy as np, itertools
from collections import Counter
m = 3; N = 27
from core import pts
P = pts(m)
def E(i):  # averaging operator over coordinate i, as 27x27 matrix (times 3)
    A = np.zeros((N, N), dtype=np.int64)
    for a in range(N):
        for b in range(N):
            if all(P[a, j] == P[b, j] for j in range(m) if j != i): A[a, b] = 1
    return A
M = np.eye(N, dtype=np.int64)
for i in range(m): M = (3 * np.eye(N, dtype=np.int64) - E(i)) @ M
# keep independent rows
rows = []; R = np.zeros((0, N))
for r in M:
    if np.linalg.matrix_rank(np.vstack([R, r])) > len(rows): rows.append(r); R = np.vstack([R, r])
M = np.array(rows); print("rank", len(rows))
A, B = M[:, :13], M[:, 13:]
fa = np.array(list(itertools.product((0, 1), repeat=13)), dtype=np.int64)
fb = np.array(list(itertools.product((0, 1), repeat=14)), dtype=np.int64)
ca = Counter(map(tuple, fa @ A.T)); cb = Counter(map(tuple, -(fb @ B.T)))
print("|B_3| (meet in the middle) =", sum(v * cb.get(k, 0) for k, v in ca.items()))
