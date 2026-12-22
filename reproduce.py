#!/usr/bin/env python3
"""Offline, clean-build verification of the five ledger refutations (Python >=3.9)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "0747db1a64949b3b1d744fa76eb46898fca7d518"
LOCK = "c565d9ad1e7c9fb8f39f2c24f40a406302c5b382e6e61b4818ba15e19170b2ef"
TC = "68218e876d2a38b1985b8590fff244a83c321783"
LOCAL = set("""Atoms Barrier Dichotomy Escape Heavy Law Light Noise Probes Prop3 Regular
            Repair Residues Tail Wedge LotteryConstruction WedgeConstruction""".split())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROWS = {"L04-C12": "PARTIAL", "H79-R1": "STATED", "H79-R3-conc": "STATED",
        "H79-P3": "STATED", "H79-R4-P-conc": "STATED"}
EXPECTED = {"axioms.tsv": "0a18289116fd4d438bf8f926a5bad8d77f545ad0f8e350de164079d821902af6",
            "negations.tsv": "c7ff0e547eddda70c72fde6bdb3f81b6e6c6ab1377c6f9760747217842f007ae",
            "print-axioms.log": "7307ab6e62a38f6443ef3309e337944c160231b15c9605bb0d86c4ed699ae433",
            "reference.tsv": "c0e195291a458be7d4ec4f46a2565c6653f810e632071b93fbca7e187a23094b",
            "replay.log": "c05ee82dedc71979771a48c916bdd036f82dd7da444b4e42f2bec8f7506be4d1"}


def check(ok, msg):
    if not ok:
        raise SystemExit("verification failed: " + str(msg))


def locked(file, sha):
    data = file.read_bytes()
    check(hashlib.sha256(data).hexdigest() == sha, file)
    return data


def receipts(name):
    lines = locked(ROOT / "audit" / name, EXPECTED[name]).decode().splitlines()
    return sorted(lines[1:] if name.endswith(".tsv") else lines)


def inputs(upstream=None):
    meta = json.loads(locked(ROOT / "reference.lock.json", LOCK))
    check(meta["upstream"] == PIN and len(meta["reference"]) == 39, "reference pin")
    sources = {}
    for rel, sha in meta["files"].items():
        data = locked(ROOT / rel, sha)
        if rel.startswith("reference/") and upstream:
            locked(upstream / rel.split("/", 1)[1], sha)
        if rel.endswith(".lean") and rel != "SealAudit.lean":
            sources[Path(rel).stem] = data
    check(len(sources) == 17 and set(sources) == LOCAL, "module inventory")
    project = sorted(sources)
    for mod, entry in meta["reference"].items():
        f = ROOT / "reference" / (mod.replace(".", "/") + ".lean")
        data = locked(f, entry["slice"])
        sources[mod] = locked(upstream / entry["path"], entry["original"]) if upstream else data
    check((ROOT / "reference/lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
          "toolchain file")
    ledger = (ROOT / "reference/ledger/STATUS.md").read_text(encoding="utf-8")
    cells = [[v.strip() for v in line.split("|")[1:-1]] for line in ledger.splitlines()
             if line.startswith("|")]
    check(sorted((r[0], r[4]) for r in cells if len(r) >= 5 and r[4] in ("PARTIAL", "STATED"))
          == sorted(ROWS.items()), "ledger inventory")
    for name in EXPECTED:
        receipts(name)
    for row in receipts("axioms.tsv"):
        deps = row.split("\t")[3]
        check(not deps or set(deps.split(",")) <= ALLOWED, row)
    check(len(receipts("negations.tsv")) == 10 and len(receipts("print-axioms.log")) == 618,
          "receipt counts")
    return sources, project


def verify(args, tmp):
    tc, packages = Path(args.toolchain).resolve(), Path(args.packages).resolve()
    up = args.upstream.resolve() if args.upstream else None
    sources, project = inputs(up)
    mode = "upstream" if up else "slice"
    env = dict(os.environ, LEAN_SYSROOT=str(tc), LEAN_NUM_THREADS="1", TMPDIR=str(tmp),
               HOME=str(tmp), XDG_CACHE_HOME=str(tmp), GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1",
               GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0")
    env["PATH"] = str(tc / "bin") + os.pathsep + env["PATH"]

    def run(*cmd):
        p = sp.run(list(map(str, cmd)), cwd=tmp, env=env, text=True, encoding="utf-8",
                   stdout=sp.PIPE, stderr=sp.STDOUT)
        check(p.returncode == 0, str(cmd) + "\n" + p.stdout[-6000:])
        return p.stdout

    def head(d):
        return run("git", "--no-optional-locks", "-C", d, "rev-parse", "HEAD").strip()

    if up:
        check(head(up) == PIN, "wrong upstream revision")
    lean = tc / "bin/lean"
    check(lean.is_file(), "supply --toolchain or FE_LEAN_TC")
    version = run(lean, "--version").strip()
    check("version 4.31.0," in version and TC in version, version)
    search = [tmp]
    manifest = json.loads((ROOT / "reference/lake-manifest.json").read_bytes())
    for pkg in manifest["packages"]:
        d = packages / pkg["name"]
        check((d / ".git").exists() and head(d) == pkg["rev"], "unpinned dependency: " + str(d))
        lib = d / ".lake/build/lib/lean"
        if lib.is_dir():
            search.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, search))
    print(version, mode, PIN, len(manifest["packages"]), "dependency pins", flush=True)
    files, ready, pending = {}, set(), set(sources)
    for mod, data in sources.items():
        src = Path(mod.replace(".", "/") + ".lean")
        (tmp / src).parent.mkdir(parents=True, exist_ok=True)
        (tmp / src).write_bytes(data)
        imports = re.findall(r"^(?:public )?import (\S+)", data.decode(), re.M)
        files[mod] = (src, set(imports).intersection(sources))
    while pending:
        mod = next((m for m in sorted(pending) if files[m][1] <= ready), None)
        check(mod is not None, "cyclic imports")
        src = files[mod][0]
        flags = (["-DwarningAsError=true"] if mod in project else
                 ["-DmaxSynthPendingDepth=3", "-DrelaxedAutoImplicit=false"])
        output = run(lean, "-j1", *flags, "-o", src.with_suffix(".olean"), src)
        if not up or mod in project:
            check("declaration uses" not in output and "error:" not in output, output)
        check((tmp / src.with_suffix(".olean")).is_file(), mod)
        pending.remove(mod)
        ready.add(mod)
        print(f"{len(ready):2}/{len(files)} {mod}", flush=True)
    (tmp / "SealAudit.lean").write_bytes((ROOT / "SealAudit.lean").read_bytes())
    out = run(lean, "-j1", "-DwarningAsError=true", "SealAudit.lean")
    lines = out.splitlines()

    def rows(label):
        return sorted(line.split("|", 1)[1].replace("|", "\t") for line in lines
                      if line.startswith(label + "|"))

    check(rows("DECL") == receipts("axioms.tsv"), "declaration or axiom drift")
    check(rows("NEGATION") == receipts("negations.tsv"), "negation mismatch")
    check(rows("SOURCE") == sorted(s.split("\t")[0] + "\t" + mode for s in rows("NEGATION")),
          "unexpected statement source")
    # Lean may wrap long axiom lists over multiple lines. Retain names and
    # order; normalize only whitespace between the printed axioms.
    pattern = r"^'([^\n]+?)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)"
    prints = []
    for name, deps in re.findall(pattern, out, re.M):
        normalized = ", ".join(s.strip() for s in deps.split(","))
        suffix = ("depends on axioms: [" + normalized + "]" if deps
                  else "does not depend on any axioms")
        prints.append("'" + name + "' " + suffix)
    want = receipts("print-axioms.log")
    check(sorted(prints) == want, ("axiom prints", len(prints), sorted(set(want) - set(prints))[:2]))
    if not up:
        check(rows("REFERENCE") == receipts("reference.tsv"), "reference audit")
    for line in rows("NEGATION"):
        print("exact negation:", line, flush=True)
    if not args.no_replay:
        if not up:
            ref = run(tc / "bin/leanchecker", "-v", "Papers", "Rubinstein")
            check(sorted(ref.splitlines()) == sorted("replaying " + m for m in sources
                  if m not in project), "standalone reference replay")
        replay = run(tc / "bin/leanchecker", "-v", *project)
        check(sorted(replay.splitlines()) == receipts("replay.log"), "proof replay")
    print(json.dumps(dict(status="PASS", mode=mode, pin=PIN, ledger_rows=len(ROWS),
                          negations=len(rows("NEGATION")), built=len(ready), proof_prints=len(prints),
                          local_declarations=len(rows("DECL")), replayed=0 if args.no_replay else
                          (len(project) if up else len(ready))), sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test", action="store_true", help="hash and ledger checks only; no Lean")
    p.add_argument("--upstream", type=Path, help="use unmodified sources from a pinned checkout")
    p.add_argument("--toolchain", default=os.getenv("FE_LEAN_TC"), help="Lean 4.31.0 root")
    p.add_argument("--packages", default=os.getenv("FE_PACKAGES"), help="prebuilt .lake/packages")
    p.add_argument("--no-replay", action="store_true", help="omit only the leanchecker pass")
    args = p.parse_args()
    if args.self_test:
        inputs(args.upstream)
        print("PASS: locked sources and receipts, 5 ledger rows; no Lean run")
        return
    if not args.toolchain or not args.packages:
        p.error("set FE_LEAN_TC and FE_PACKAGES or provide --toolchain and --packages")
    with tempfile.TemporaryDirectory(prefix="formal-econ-") as folder:
        verify(args, Path(folder))


if __name__ == "__main__":
    main()
