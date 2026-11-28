#!/usr/bin/env python3
"""Contract of `--parallel --parallel-strict`.

If Pluto proposes a parallel loop, strict mode certifies exactly that loop or
fails with exit 1.  If Pluto proposes none, strict mode behaves as `--parallel`.
The first part runs programs on which Pluto proposes no parallel loop; the
second injects a hint on a dependence-carrying loop (Pluto itself is run
unchanged, only its `<loop>` extension is replaced), which strict mode must
reject and the default mode may drop.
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

        # Pluto proposes no parallel loop: strict mode is the default mode.
        for name, program in (("recurrence", RECURRENCE), ("seq", SEQ)):
            for route, rflags in ROUTES.items():
                for form, fflags in FORMS.items():
                    label = f"no-hint {name} {route} {form}"
                    base = [POLOPT, *rflags, "--parallel", *fflags]
                    rc0, out0 = run([*base, program], env, work)
                    rc1, out1 = run([*base, "--parallel-strict", program], env, work)
                    require(rc0 == 0, f"{label}: default mode failed (exit {rc0}):\n{out0}")
                    require(rc1 == 0, f"{label}: strict mode failed (exit {rc1}):\n{out1}")
                    require("status=rejected" not in out1, f"{label}: strict mode reported a rejection:\n{out1}")
                    require(out1 == out0, f"{label}: strict output differs from default output")
                    require("parallel for" not in out1, f"{label}: unexpected parallel loop:\n{out1}")
                    print(f"[parallel-strict] PASS {label}: exit 0, output equal to default mode")
                    cases += 1

        # Pluto proposes a loop that carries a dependence: strict mode fails.
        for route, rflags in ROUTES.items():
            for form, fflags in FORMS.items():
                label = f"rejected-hint recurrence {route} {form}"
                base = [POLOPT, *rflags, "--parallel", *fflags]
                rc0, out0 = run([*base, RECURRENCE], injected, work)
                rc1, out1 = run([*base, "--parallel-strict", RECURRENCE], injected, work)
                require(rc0 == 0, f"{label}: default mode failed (exit {rc0}):\n{out0}")
                require(SKIPPED in out0 and "parallel for" not in out0,
                        f"{label}: default mode did not drop the hint to sequential code:\n{out0}")
                require(rc1 == 1, f"{label}: strict mode exit {rc1}, expected 1:\n{out1}")
                require(REJECTED in out1, f"{label}: strict rejection not reported:\n{out1}")
                require("== Optimized Loop ==" not in out1, f"{label}: strict mode printed a loop:\n{out1}")
                print(f"[parallel-strict] PASS {label}: default exit 0, strict exit 1")
                cases += 1

        # A certifiable hint is unaffected.
        rc, out = run([POLOPT, *ROUTES["notile"], "--parallel", "--parallel-strict", MATMUL], env, work)
        require(rc == 0 and "parallel for" in out and "status=rejected" not in out,
                f"matmul strict failed (exit {rc}):\n{out}")
        print("[parallel-strict] PASS certifiable hint matmul notile: exit 0, parallel for")
        cases += 1
    print(f"[parallel-strict] OK ({cases} cases)")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (AssertionError, subprocess.TimeoutExpired) as exc:
        print(f"[parallel-strict] FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
