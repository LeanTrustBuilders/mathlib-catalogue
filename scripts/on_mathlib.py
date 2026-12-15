#!/usr/bin/env python3
"""Moves this checkout of the catalogue to another Mathlib, for a branch `mathlib-<commit12>`.

    python3 scripts/on_mathlib.py <Mathlib commit> [--failures failures.md]

Sets Mathlib's commit and TrustAnnotations' branch for its toolchain in lakefile.toml, updates the manifest,
and builds each module of the catalogue. A module that does not build on this Mathlib is removed, with those
that import it (trust-extract reads every module it finds), so that one proof to repair does not hold back
the others; the failures are written to a file, for an issue. Fails when no module builds. Only the
standard library; needs `lake`, `git` and the network.
"""
import argparse
import re
import subprocess
import sys
import urllib.request
from pathlib import Path

ANNOTATIONS = "https://github.com/LeanTrustBuilders/annotations"
ROOT = Path("MathlibCatalogue.lean")


def run(*cmd: str, check: bool = True) -> subprocess.CompletedProcess:
    print("+", " ".join(cmd), flush=True)
    r = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check and r.returncode != 0:
        raise SystemExit(f"{r.stdout}\n{' '.join(cmd)} failed ({r.returncode})")
    return r


def annotations_rev(toolchain: str) -> str:
    """TrustAnnotations' branch for a toolchain: `main` has the newest, `lean-<version>` each older one."""
    branch = "lean-" + toolchain.rsplit(":", 1)[-1]
    return branch if run("git", "ls-remote", "--heads", ANNOTATIONS, branch).stdout.strip() else "main"


def with_rev(lakefile: str, package: str, rev: str) -> str:
    """`lakefile` with the `rev` of a required package replaced."""
    out, n = re.subn(rf'(name = "{package}"\n(?:[^\[\n].*\n)*?rev = )"[^"]*"', rf'\g<1>"{rev}"', lakefile)
    if n != 1:
        raise SystemExit(f"lakefile.toml: no single `rev` for {package}")
    return out


def imports(module: str) -> list[str]:
    text = Path(module.replace(".", "/") + ".lean").read_text()
    return re.findall(r"^import (MathlibCatalogue\.\S+)", text, re.M)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("commit")
    ap.add_argument("--failures", default="failures.md")
    a = ap.parse_args()
    if not re.fullmatch(r"[0-9a-f]{40}", a.commit):
        raise SystemExit("give Mathlib's full commit hash")
    url = f"https://raw.githubusercontent.com/leanprover-community/mathlib4/{a.commit}/lean-toolchain"
    toolchain = urllib.request.urlopen(url, timeout=60).read().decode().strip()
    lakefile = Path("lakefile.toml")
    text = with_rev(lakefile.read_text(), "mathlib", a.commit)
    lakefile.write_text(with_rev(text, "TrustAnnotations", annotations_rev(toolchain)))
    Path("lean-toolchain").write_text(toolchain + "\n")
    print(run("lake", "update").stdout)
    Path("lean-toolchain").write_text(toolchain + "\n")  # `lake update` may have moved it
    print(run("lake", "exe", "cache", "get").stdout[-2000:])

    modules = re.findall(r"^import (MathlibCatalogue\.\S+)", ROOT.read_text(), re.M)
    failed: dict[str, str] = {}
    for m in modules:
        r = run("lake", "build", m, check=False)
        if r.returncode != 0:
            failed[m] = r.stdout[-3000:]
    while more := [m for m in modules if m not in failed and any(i in failed for i in imports(m))]:
        for m in more:
            failed[m] = "imports a module that does not build"
    kept = [m for m in modules if m not in failed]
    if not kept:
        raise SystemExit("no module of the catalogue builds on this Mathlib")
    ROOT.write_text("".join(f"import {m}\n" for m in kept))
    for m in failed:
        Path(m.replace(".", "/") + ".lean").unlink()
    print(run("lake", "build").stdout[-2000:])
    if failed:
        Path(a.failures).write_text(
            f"These modules do not build on Mathlib {a.commit} ({toolchain}), and are left out of the branch "
            f"`mathlib-{a.commit[:12]}`: what they characterize carries no review to or from that version.\n\n"
            + "".join(f"### `{m}`\n\n```\n{log}\n```\n\n" for m, log in failed.items()))
    print(f"{len(kept)} modules build; left out: {', '.join(failed) or 'none'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
