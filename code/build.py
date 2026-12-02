import numpy as np, itertools, time
from core import D
def lift(Dsmall, ms, m):
    """Embed functions on <=2 coordinates into Z_3^m: all {-1,0,1} degree-1 functions on Z_3^m (lemma: <= 2 coords)."""
    from core import pts
    P = pts(m); out = set()
    for j, k in itertools.combinations(range(m), 2):
        idx = P[:, j] + 3 * P[:, k]          # index into Z_3^2 table (x_j least significant)
        for d in Dsmall: out.add(tuple(d[idx]))
    return np.array(sorted(out), dtype=np.int8)
def extend(B, Dm):
    """All Boolean degree<=2 functions on Z_3^(m+1) from B (on Z_3^m): concat(f0, f0+d1, f0+d2)."""
    out = []
    for f0 in B:
        V = Dm[np.all((Dm >= -f0) & (Dm <= 1 - f0), axis=1)]
        G = (V + f0).astype(np.int8)
        for g1 in G:
            for g2 in G: out.append(np.concatenate([f0, g1, g2]))
    return np.array(out, dtype=np.int8)
if __name__ == "__main__":
    t = time.time()
    D2 = D(2); D3 = lift(D2, 2, 3); D4 = lift(D2, 2, 4)
    print("|D3|", len(D3), "(brute force 183)", "|D4|", len(D4))
    B2 = np.array([list(v) for v in itertools.product((0, 1), repeat=9)], dtype=np.int8)[:, ::-1].copy()
    B3 = extend(B2, D2); print("|B3|", len(B3), f"{time.time()-t:.1f}s")
    # B4 via counting first
    tot = 0; counts = []
    for f0 in B3:
        v = int(np.all((D3 >= -f0) & (D3 <= 1 - f0), axis=1).sum()); tot += v * v
    print("|B4| =", tot, f"{time.time()-t:.1f}s")
    np.save("B3.npy", B3); np.save("D3.npy", D3); np.save("D4.npy", D4)
