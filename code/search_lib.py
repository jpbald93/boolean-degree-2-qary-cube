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
