# Feasibility: Boolean f on Z_q^n, degree <= d (base-0 mixed differences of order > d vanish), all n relevant.
# Writes the CP-SAT model to model_q{q}_d{d}_n{n}.txt so the search is reproducible without the code,
# and the witness (if one exists) to witness/feas_q{q}_d{d}_n{n}.txt.
import itertools, sys, time, os
from ortools.sat.python import cp_model
q, d, n = map(int, sys.argv[1:4]); tl = float(sys.argv[4]); seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
P = list(itertools.product(range(q), repeat=n)); I = {p: k for k, p in enumerate(P)}
m = cp_model.CpModel(); f = [m.NewBoolVar("") for _ in P]
for x in P:
    U = [i for i in range(n) if x[i]]
    if len(U) <= d: continue
    terms = []
    for r in range(len(U) + 1):
        for T in itertools.combinations(U, r):
            y = tuple(v if i in T else 0 for i, v in enumerate(x)); terms.append((-1) ** (len(U) - r) * f[I[y]])
    m.Add(sum(terms) == 0)
m.Add(f[0] == 0)
for i in range(n):                         # relevant: some x with f(x) != f(x + e_i)
    ts = []
    for x in P:
        y = list(x); y[i] = (y[i] + 1) % q; a, b = f[I[x]], f[I[tuple(y)]]
        t = m.NewBoolVar(""); m.AddBoolOr([a, b]).OnlyEnforceIf(t); m.AddBoolOr([a.Not(), b.Not()]).OnlyEnforceIf(t); ts.append(t)
    m.AddBoolOr(ts)

# ship the model itself: a fixed, readable encoding of every constraint
with open(f"model_q{q}_d{d}_n{n}.txt", "w") as fh:
    fh.write(f"# CP-SAT model: Boolean f on Z_{q}^{n} of degree <= {d}, all {n} coordinates relevant.\n")
    fh.write(f"# variables: {len(f)} booleans, one per tuple of Z_{q}^{n} in itertools.product order; f[0] = 0.\n")
    fh.write("# constraints: (1) every mixed difference of order > d vanishes; (2) for each coordinate i,\n"
             "# some x has f(x) != f(x + e_i); (3) f[0] = 0.\n\n")
    fh.write(m.Proto().__str__() + "\n")

s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl; s.parameters.num_workers = 4; s.parameters.random_seed = seed
t0 = time.time(); r = s.Solve(m)
status = s.StatusName(r)
print(f"q={q} d={d} n={n}: {status} {time.time()-t0:.1f}s  (model written to model_q{q}_d{d}_n{n}.txt)", flush=True)
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    os.makedirs("witness", exist_ok=True)
    with open(f"witness/feas_q{q}_d{d}_n{n}.txt", "w") as fh:
        fh.write("".join(str(s.Value(v)) for v in f))
    print("witness saved to witness/", flush=True)
sys.exit(0 if r in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE) else 1)
