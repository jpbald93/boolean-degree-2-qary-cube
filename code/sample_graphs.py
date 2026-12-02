# Sample degree-2 Boolean functions on Z_q^n with all variables relevant; report their interaction graphs.
# The witness for each seed is generated here by feas.py, so nothing has to be shipped in advance;
# witnesses that do exist in witness/ are reused.
import itertools, sys, os, subprocess
import numpy as np
q, n, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
tl = sys.argv[4] if len(sys.argv) > 4 else "300"
os.makedirs("witness", exist_ok=True)
for seed in range(k):
    path = f"witness/feas_q{q}_d2_n{n}.txt"
    if not os.path.exists(path):
        subprocess.run([sys.executable, "feas.py", str(q), "2", str(n), tl, str(seed)], capture_output=True)
    if not os.path.exists(path):
        sys.exit(f"seed {seed}: feas.py produced no witness for q={q}, n={n} within {tl}s; "
                 f"raise the time limit or run feas.py by hand")
    v = np.array([int(c) for c in open(path).read()], dtype=float)
    F = v.reshape((q,) * n)   # axis i <-> coordinate i (feas.py uses itertools.product order)
    cen = lambda A, ax: A - A.mean(axis=ax, keepdims=True)
    E = [(i, j) for i, j in itertools.combinations(range(n), 2) if np.abs(cen(cen(F, i), j)).max() > 1e-9]
    deg = [sum(1 for e in E if u in e) for u in range(n)]
    print(f"seed {seed}: edges {E}  degrees {deg}  universal vertex: {any(d == n - 1 for d in deg)}")
