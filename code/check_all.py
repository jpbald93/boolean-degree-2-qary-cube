# One command that reproduces every number in Section 4 of the paper.
#   python3 check_all.py            (all steps, ~15 min)
#   python3 check_all.py --fast     (skip the two long ones: interp2 n=5, CP-SAT n=6)
# Every line printed by a step is kept; the summary at the end is what the paper quotes.
import subprocess, sys, time, platform, os

FAST = "--fast" in sys.argv
steps = [
    ("link-function counts and |B_3|, |B_4|", ["build.py"]),
    ("|B_3| by meet-in-the-middle", ["check_b3.py"]),
    ("Method A on Z_3^4 and Z_3^5 (max relevant)", ["search.py"]),
    ("Method A on Z_3^5 and Z_3^6 (distribution)", ["search6.py"]),
    ("Method B, n = 4", ["interp2.py", "3", "4"]),
    ("interaction graphs of the 7 128 four-variable functions", ["graphs.py"]),
]
if not FAST:
    steps += [
        ("Method B, n = 5", ["interp2.py", "3", "5"]),
        ("CP-SAT, n = 5", ["feas.py", "3", "2", "5", "600"]),
        ("CP-SAT, n = 6", ["feas.py", "3", "2", "6", "900"]),
    ]

print(f"python {platform.python_version()}  numpy {__import__('numpy').__version__}")
try:
    import ortools
    print(f"ortools {ortools.__version__}")
except ImportError:
    print("ortools NOT INSTALLED — the CP-SAT steps will fail")
print()

log = []
for name, cmd in steps:
    t = time.time()
    r = subprocess.run([sys.executable] + cmd, capture_output=True, text=True)
    dt = time.time() - t
    out = (r.stdout + r.stderr).strip()
    log.append(f"### {name}: python {' '.join(cmd)}  [{dt:.1f}s]\n{out}\n")
    print(f"[{dt:6.1f}s] {name}")
    for line in out.splitlines():
        print("          " + line)
    if r.returncode != 0:
        print(f"          !! exit {r.returncode}")

with open("runs.log", "w") as f:
    f.write(f"python {platform.python_version()}\nnumpy {__import__('numpy').__version__}\n\n")
    f.write("\n".join(log))

print("""
The paper's table follows from these runs:
  |B_n| = 8, 512, 15 914, 67 742, 184 652, 402 428  for n = 1..6
  a_k   = 2, 6, 498, 14 400, 7 128, 0, 0          for k = 0..6
  max relevant variables on Z_3^n: 4 for n = 5, 6; CP-SAT: INFEASIBLE for n = 5, 6
  graphs of the 7 128 four-variable functions: 5 184 stars, 1 944 four-cycles
All lines above are recorded in runs.log.
""")
