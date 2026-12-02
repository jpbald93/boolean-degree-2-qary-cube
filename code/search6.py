import numpy as np, time
from build import extend, lift
from core import D
from search_lib import relmask
t = time.time()
B3 = np.load("B3.npy"); D2 = D(2); D3 = lift(D2, 2, 3); D4 = lift(D2, 2, 4); D5 = lift(D2, 2, 5)
B4 = extend(B3, D3); B5 = np.unique(extend(B4, D4), axis=0)
print("|B5| =", len(B5), " |D5| =", len(D5), f"{time.time()-t:.1f}s")
r5 = relmask(B5, 5)
print("relevant-count distribution on Z_3^5:", np.bincount([bin(int(x)).count('1') for x in r5], minlength=6))
np.save("B5.npy", B5)
lookup = {B5[i].tobytes(): int(r5[i]) for i in range(len(B5))}
tot6 = 0; best = 0; dist = np.zeros(8, dtype=np.int64)
for i, f0 in enumerate(B5):
    ok = np.all((D5 >= -f0) & (D5 <= 1 - f0), axis=1)
    V = D5[ok]; G = (V + f0).astype(np.int8)
    masks = np.array([lookup[g.tobytes()] for g in G]); nz = np.any(V != 0, axis=1)
    tot6 += len(G) ** 2
    for a in range(len(G)):
        u = masks[a] | masks | r5[i]
        c = np.array([bin(int(x)).count('1') for x in u]) + (nz[a] | nz)
        best = max(best, int(c.max()))
        dist += np.bincount(c, minlength=8)[:8]
print("|B6| =", tot6, " max relevant on Z_3^6:", best, " distribution:", dist.tolist(), f"{time.time()-t:.1f}s")
