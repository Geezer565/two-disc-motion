"""Rebuild the schedule proofs, audit named theorems and replay on fresh Std."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
REPO = HERE.parent
LOCAL = REPO / "lean-4.12.0-windows/bin/lean.exe"
REPLAY = HERE / "ReplayProject.lean"
if not REPLAY.exists():
    REPLAY = HERE.parent.parent / "lean/ReplayProject.lean"

INSPECT = """import Lean.Replay
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do
    let (data, _) ← readModuleData (← findOLean arg.toName)
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println ci.name
"""


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def source_theorems(module, data):
    """Track the simple named namespace/section syntax used by these modules."""
    source = data.decode("utf-8-sig")
    require(re.findall(r"^import\s+(\S+)", source, re.M) == ["Std"], module)
    require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|extern)\b",
                          source), module + " has a disallowed declaration or tactic")
    stack, names = [], []
    for line in source.splitlines():
        if m := re.fullmatch(r"(namespace|section)(?:\s+([\w.']+))?\s*", line):
            stack.append((m[1], m[2]))
        elif m := re.fullmatch(r"end(?:\s+([\w.']+))?\s*", line):
            require(stack and stack.pop()[1] == m[1], module + " unmatched " + line)
        elif m := re.match(r"^(?:theorem|lemma)\s+([\w.']+)", line):
            ns = [n for kind, n in stack if kind == "namespace"]
            require(ns and ns[0] == module, module + " wrong namespace " + line)
            names.append(".".join(ns + [m[1]]))
    # Lean permits a top-level namespace to run through the end of the file.
    require(names and stack in ([], [("namespace", module)]),
            module + " has missing names or unclosed nested scopes")
    return names


def verify(lean, replay, summary=False):
    modules = ["Fan", "Cut", "Locks", "Balance"]
    require(replay.is_file(), "Supply --replay pointing to ReplayProject.lean")
    scratch = REPO / "tmp" if LOCAL.exists() else None
    if scratch is not None:
        scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="laws-", dir=scratch) as path:
        work = Path(path)
        env = dict(os.environ, LEAN_PATH=str(work),
                   PATH=str(lean.parent) + os.pathsep + os.environ.get("PATH", ""))

        def run(*args):
            result = subprocess.run([str(lean), *args], cwd=work, env=env,
                                    capture_output=True, encoding="utf-8", errors="replace")
            out = (result.stdout + result.stderr).strip()
            require(result.returncode == 0 and "warning:" not in out and "sorryAx" not in out,
                    out[-5000:])
            return out

        version = run("--version")
        require("version 4.12.0," in version, version)
        print(version)
        names = []
        for module in modules:
            file = module + ".lean"
            data = (HERE / file).read_bytes()
            found = source_theorems(module, data)
            names.extend(found)
            (work / file).write_bytes(data)
            run("-DwarningAsError=true", "-o", module + ".olean", file)
            print("Built", file, hashlib.sha256(data).hexdigest(), len(found), "theorems")

        code = "".join("import " + m + "\n" for m in modules)
        code += "".join(f"#check {n}\n#print axioms {n}\n" for n in names)
        (work / "Statements.lean").write_text(code, encoding="utf-8")
        out = run("Statements.lean")
        if not summary:
            print(out)
        used = set()
        for name in names:
            m = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", out)
            if m:
                declared = set(m[1].split(", "))
                require(declared <= {"propext", "Classical.choice", "Quot.sound"}, name)
                used.update(declared)
            else:
                require(f"'{name}' does not depend on any axioms" in out, name)
        print("Axioms", sorted(used))
        shutil.copyfile(replay, work / "ReplayProject.lean")
        result = run("--run", "ReplayProject.lean", *modules)
        require("PASS fresh kernel replay with Std as base" in result, result)
        print(result)
        m = re.search(r"skipped (\d+) unsafe/partial entries", result)
        require(m is not None, "Missing skip count")
        if int(m[1]) > 0:
            (work / "Inspect.lean").write_text(INSPECT, encoding="utf-8")
            skipped = run("--run", "Inspect.lean", *modules).splitlines()
            require(len(skipped) == int(m[1]), "Inconsistent skip count")
            for name in skipped:
                require(name.endswith(("._cstage1", "._cstage2")),
                        "Unexpected skipped declaration: " + name)
                if not summary:
                    print("Compiler stage", name)
            print("All skipped entries are compiler stages.")
        print("PASS", len(modules), "modules and", len(names), "named theorem audits")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=LOCAL if LOCAL.exists() else shutil.which("lean"))
    parser.add_argument("--replay", type=Path, default=REPLAY)
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args()
    if not args.lean:
        parser.error("Supply --lean pointing to Lean 4.12.0")
    verify(Path(args.lean).resolve(), args.replay.resolve(), args.summary)
