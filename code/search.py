import numpy as np, time
from build import extend, lift
from core import D
def relmask(G, m):
    """relevance bitmask for each row of G (functions on Z_3^m, x_0 least significant)."""
    F = G.reshape((len(G),) + (3,) * m)
    r = np.zeros(len(G), dtype=np.int64)
    for j in range(m):
        ax = 1 + (m - 1 - j)
        dep = np.any((F != np.roll(F, 1, axis=ax)).reshape(len(G), -1), axis=1)
        r |= dep.astype(np.int64) << j
    return r
t = time.time()
B3 = np.load("B3.npy"); D3 = np.load("D3.npy"); D4 = np.load("D4.npy")
B4 = extend(B3, D3); print("|B4| built:", len(B4), f"{time.time()-t:.1f}s")
B4 = np.unique(B4, axis=0); print("distinct:", len(B4))
r4 = relmask(B4, 4)
print("relevant-count distribution on Z_3^4:", np.bincount([bin(x).count('1') for x in r4]))
lookup = {B4[i].tobytes(): r4[i] for i in range(len(B4))}
# n = 5: f = (g0, g1, g2), g_a in B4, g_a - g0 in D4. All relevant iff r(g0)|r(g1)|r(g2) == 15 and not g0==g1==g2.
tot5 = 0; hits = []; maxrel = 0
for i, f0 in enumerate(B4):
    ok = np.all((D4 >= -f0) & (D4 <= 1 - f0), axis=1)
    V = D4[ok]; G = (V + f0).astype(np.int8)
    masks = np.array([lookup[g.tobytes()] for g in G])
    nz = np.any(V != 0, axis=1)
    tot5 += len(G) ** 2
    # best union over pairs (including zero delta == f0 itself, which is in V since 0 in D4)
    for a in range(len(G)):
        u = masks[a] | masks | r4[i]
        good = (u == 15) & (nz[a] | nz)
        if good.any():
            hits.append((i, a, int(np.argmax(good))))
        # track max relevant for n=5: popcount(union) + 1 if some delta nonzero
        c = np.array([bin(x).count('1') for x in u]) + (nz[a] | nz)
        maxrel = max(maxrel, c.max())
    if len(hits) > 50: break
print("|B5| =", tot5 if not hits else "(stopped early)", " max relevant on Z_3^5:", maxrel, " hits:", len(hits), f"{time.time()-t:.1f}s")
if hits:
    i, a, b = hits[0]; f0 = B4[i]
    ok = np.all((D4 >= -f0) & (D4 <= 1 - f0), axis=1); G = (D4[ok] + f0).astype(np.int8)
    f = np.concatenate([f0, G[a], G[b]]); np.save("ex5.npy", f); print("example saved")
