import itertools, numpy as np
# index of x in Z_3^m: sum x_i 3^i  (x_0 least significant). New coordinate appended as most significant.
def pts(m): return np.array(list(itertools.product(range(3), repeat=m)))[:, ::-1]  # row k has x with index k
def D(m):
    """All {-1,0,1}-valued functions c + sum_j h_j(x_j) on Z_3^m (degree <= 1), brute force."""
    P = pts(m); out = set()
    hs = list(itertools.product(range(-2, 3), repeat=2))
    for c in (-1, 0, 1):
        for H in itertools.product(hs, repeat=m):
            v = np.full(3**m, c)
            for j, (h1, h2) in enumerate(H):
                v = v + np.where(P[:, j] == 1, h1, 0) + np.where(P[:, j] == 2, h2, 0)
            if v.min() >= -1 and v.max() <= 1: out.add(tuple(v))
    return np.array(sorted(out), dtype=np.int8)
def relevant(f, m):
    """bitmask of relevant coordinates of 0/1 vector f on Z_3^m"""
    F = f.reshape((3,) * m)  # axis order: most significant first -> axis k is coordinate m-1-k
    r = 0
    for j in range(m):
        ax = m - 1 - j
        if not np.all(F == np.roll(F, 1, axis=ax)): r |= 1 << j
    return r
