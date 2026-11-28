#!/usr/bin/env python3
"""Contract of `--parallel` (strict by default; `--parallel-strict` is a synonym).

If Pluto proposes a parallel loop, exactly that loop is certified or polopt
fails with exit 1.  If Pluto proposes none, the result is sequential and the
compilation succeeds.  `--parallel-search` keeps the former fallback.  The
first part runs programs on which Pluto proposes no parallel loop; the second
injects a hint on a dependence-carrying loop (Pluto itself is run unchanged,
only its `<loop>` extension is replaced), which the default mode must reject
and `--parallel-search` drops to sequential code.
"""

from __future__ import annotations

import os
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
POLOPT = ROOT / "polopt"
RECURRENCE = ROOT / "tests" / "parallel-strict" / "recurrence.loop"
SEQ = ROOT / "tests" / "polopt-generated" / "inputs" / "seq.loop"
MATMUL = ROOT / "tests" / "polopt-generated" / "inputs" / "matmul.loop"
REJECTED = "[parallel-validation] status=rejected source=pluto-hint reason=no-certifiable-dimension"
SKIPPED = "[parallel-validation] status=skipped source=pluto-hint reason=no-certifiable-dimension"
COMPAT = ["--smartfuse", "--nointratileopt", "--noprevector", "--nounrolljam", "--nodiamond-tile"]
ROUTES = {"notile": ["--notile", *COMPAT], "tiled": ["--tile", *COMPAT]}
FORMS = {"single": [], "multipar": ["--multipar"]}

WRAPPER = '''#!/usr/bin/env python3
import os, re, subprocess, sys
from pathlib import Path
rc = subprocess.run([os.environ["POLCERT_STRICT_REAL_PLUTO"], *sys.argv[1:]]).returncode
out = Path(sys.argv[-1] + ".afterscheduling.scop")
if rc == 0 and out.exists():
    text = out.read_text()
    names = re.search(r"<scatnames>\\s*(.*?)\\s*</scatnames>", text, re.S).group(1).split()
    loops = "".join(f"{n}\\n1\\n1\\nnone\\n1\\n" for n in names)
    text = re.sub(r"<loop>.*?</loop>", "", text, flags=re.S)
    out.write_text(text.replace("</OpenScop>", f"<loop>\\n{len(names)}\\n{loops}</loop>\\n</OpenScop>"))
sys.exit(rc)
'''


def real_pluto() -> str:
    configured = os.environ.get("POLCERT_PLUTO", "").strip()
    if configured:
        return configured
    return "/pluto/tool/pluto" if Path("/pluto/tool/pluto").exists() else shutil.which("pluto") or "pluto"


def run(args, env, cwd):
    proc = subprocess.run([str(a) for a in args], cwd=cwd, env=env, text=True, timeout=600,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    return proc.returncode, proc.stdout


def require(cond, message):
    if not cond:
        raise AssertionError(message)


def main() -> int:
    if not POLOPT.exists():
        print(f"[parallel-strict] missing executable: {POLOPT}", file=sys.stderr)
        return 2
    env = os.environ.copy()
    env.setdefault("COMPCERT_CONFIG", str(ROOT / "polcert.ini"))
    pluto = real_pluto()
    cases = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        wrapper = work / "injected-hint-pluto"
        wrapper.write_text(WRAPPER)
        wrapper.chmod(wrapper.stat().st_mode | stat.S_IXUSR)
        injected = {**env, "POLCERT_PLUTO": str(wrapper), "POLCERT_STRICT_REAL_PLUTO": pluto}

        # Pluto proposes no parallel loop: success, sequential, in every mode.
        for name, program in (("recurrence", RECURRENCE), ("seq", SEQ)):
            for route, rflags in ROUTES.items():
                for form, fflags in FORMS.items():
                    label = f"no-hint {name} {route} {form}"
                    base = [POLOPT, *rflags, "--parallel", *fflags]
                    rc0, out0 = run([*base, program], env, work)
                    rc1, out1 = run([*base, "--parallel-strict", program], env, work)
                    rc2, out2 = run([*base, "--parallel-search", program], env, work)
                    require(rc0 == 0, f"{label}: default mode failed (exit {rc0}):\n{out0}")
                    require("status=rejected" not in out0, f"{label}: default mode reported a rejection:\n{out0}")
                    require(rc1 == 0 and out1 == out0, f"{label}: --parallel-strict differs from --parallel:\n{out1}")
                    require(rc2 == 0 and out2 == out0, f"{label}: --parallel-search differs from --parallel:\n{out2}")
                    require("parallel for" not in out0, f"{label}: unexpected parallel loop:\n{out0}")
                    print(f"[parallel-strict] PASS {label}: exit 0, sequential, same output with --parallel-strict and --parallel-search")
                    cases += 1

        # Pluto proposes a loop that carries a dependence: the default mode and
        # --parallel-strict fail, --parallel-search drops the hint.
        for route, rflags in ROUTES.items():
            for form, fflags in FORMS.items():
                label = f"rejected-hint recurrence {route} {form}"
                base = [POLOPT, *rflags, "--parallel", *fflags]
                rc0, out0 = run([*base, RECURRENCE], injected, work)
                rc1, out1 = run([*base, "--parallel-strict", RECURRENCE], injected, work)
                rc2, out2 = run([*base, "--parallel-search", RECURRENCE], injected, work)
                for mode, rc, out in (("default", rc0, out0), ("--parallel-strict", rc1, out1)):
                    require(rc == 1, f"{label}: {mode} exit {rc}, expected 1:\n{out}")
                    require(REJECTED in out, f"{label}: {mode} rejection not reported:\n{out}")
                    require("== Optimized Loop ==" not in out, f"{label}: {mode} printed a loop:\n{out}")
                require(rc2 == 0 and SKIPPED in out2 and "parallel for" not in out2,
                        f"{label}: --parallel-search did not drop the hint to sequential code:\n{out2}")
                print(f"[parallel-strict] PASS {label}: default and --parallel-strict exit 1, --parallel-search exit 0")
                cases += 1

        # A certifiable hint is unaffected.
        rc, out = run([POLOPT, *ROUTES["notile"], "--parallel", MATMUL], env, work)
        rc1, out1 = run([POLOPT, *ROUTES["notile"], "--parallel", "--parallel-strict", MATMUL], env, work)
        require(rc == 0 and "parallel for" in out and "status=rejected" not in out and out1 == out,
                f"matmul failed (exit {rc}):\n{out}")
        print("[parallel-strict] PASS certifiable hint matmul notile: exit 0, parallel for, same with --parallel-strict")
        cases += 1

        # Flag combinations.
        for args, needle in ((["--parallel-search"], "--parallel-search requires --parallel"),
                             (["--parallel", "--parallel-strict", "--parallel-search"], "contradictory")):
            rc, out = run([POLOPT, *args, RECURRENCE], env, work)
            require(rc != 0 and needle in out, f"{' '.join(args)}: expected rejection '{needle}' (exit {rc}):\n{out}")
            print(f"[parallel-strict] PASS {' '.join(args)}: rejected")
            cases += 1
    print(f"[parallel-strict] OK ({cases} cases)")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (AssertionError, subprocess.TimeoutExpired) as exc:
        print(f"[parallel-strict] FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
