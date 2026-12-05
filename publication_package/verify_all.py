#!/usr/bin/env python3
"""
verify_all.py — Hardened One-Command Automated Verification Harness (Release v22.1)

Enforces 6 end-to-end reproducibility & logical-soundness checks:
  [1/6] Enumerates all registered Lean 4 modules in `lean4_formal/QROMExactConstants.lean`
        and records exact toolchain + Mathlib commit metadata.
  [2/6] Comment- and string-stripped forbidden-token scan across 100% of registered modules:
        - Logical escapes: sorry, admit, sorryAx, native_decide, ofReduceBool,
          trustCompiler, debug.skipKernelTC, unsafe, implemented_by, extern, custom `axiom`
        - Build-hygiene overrides: maxHeartbeats, maxRecDepth
  [3/6] Runs `lake build QROMExactConstants` (must exit 0).
  [4/6] Runs `lake env lean audit_axioms.lean` and enforces:
        - 1-to-1 exact match between expected unique `#print axioms` target names and audited output
        - Every audited theorem depends exclusively on a subset of `{propext, Classical.choice, Quot.sound}`
        - Zero stray errors, warnings, or unparsed lines
  [5/6] Cross-checks that EVERY Lean symbol cited in `paper.tex`'s traceability table
        appears in the verified pure-axiom audited theorem set.
  [6/6] Independently verifies all headline exact rational constants in Python `fractions.Fraction`
        arithmetic (and optionally writes `SHA256SUMS.txt` with `--write-manifest`).

Usage:
    python publication_package/verify_all.py [--write-manifest]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean4_formal"
PUB_DIR = ROOT / "publication_package"
UMBRELLA = LEAN_DIR / "QROMExactConstants.lean"
AUDIT_FILE = LEAN_DIR / "audit_axioms.lean"
PAPER_TEX = PUB_DIR / "paper.tex"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Logical-soundness escape tokens + build-hygiene overrides
FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("debug.skipKernelTC", re.compile(r"debug\.skipKernelTC")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("maxHeartbeats", re.compile(r"\bmaxHeartbeats\b")),
    ("maxRecDepth", re.compile(r"\bmaxRecDepth\b")),
    ("custom axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
]


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 block comments `/- ... -/` (nested), line comments `-- ...`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend([" ", " "])
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend([" ", " "])
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.extend([" ", " "])
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.extend([" ", " "])
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def get_registered_modules() -> list[Path]:
    modules: list[Path] = []
    for line in UMBRELLA.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\s*import\s+(QROMExactConstants\.[\w.]+)\s*$", line)
        if m:
            rel = Path(*m.group(1).split(".")).with_suffix(".lean")
            full = LEAN_DIR / rel
            if not full.exists():
                raise FileNotFoundError(f"Registered module missing: {full}")
            modules.append(full)
    return modules


def get_all_library_files() -> list[Path]:
    return sorted((LEAN_DIR / "QROMExactConstants").glob("*.lean"))


def read_toolchain_info() -> tuple[str, str]:
    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads((LEAN_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_rev = next(
        (p.get("rev", "unknown") for p in manifest.get("packages", []) if p.get("name") == "mathlib"),
        "unknown",
    )
    return tc, mathlib_rev


def scan_forbidden_tokens(modules: list[Path]) -> tuple[int, list[str]]:
    total_lines = 0
    violations: list[str] = []
    for mod in modules:
        raw = mod.read_text(encoding="utf-8")
        total_lines += raw.count("\n") + (1 if raw and not raw.endswith("\n") else 0)
        cleaned = strip_lean_comments_and_strings(raw)
        for label, pat in FORBIDDEN_PATTERNS:
            for match in pat.finditer(cleaned):
                lineno = cleaned[: match.start()].count("\n") + 1
                violations.append(f"{mod.name}:{lineno}: forbidden token '{label}'")
    return total_lines, violations


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    return env


def run_build(env: dict[str, str]) -> None:
    print("[3/6] Running `lake build QROMExactConstants` ...")
    proc = subprocess.run(
        ["lake", "build", "QROMExactConstants"],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"`lake build QROMExactConstants` failed with code {proc.returncode}")
    print("      Build succeeded (exit 0).")


def run_axiom_audit(env: dict[str, str]) -> tuple[set[str], int]:
    print("[4/6] Running `lake env lean audit_axioms.lean` ...")
    expected_list: list[str] = []
    for line in AUDIT_FILE.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\s*#print\s+axioms\s+([\w.]+)\s*$", line)
        if m:
            expected_list.append(m.group(1))
    expected_set = set(expected_list)
    if len(expected_set) != len(expected_list):
        dups = [x for x in expected_set if expected_list.count(x) > 1]
        raise RuntimeError(f"Duplicate `#print axioms` directives found: {sorted(dups)}")

    proc = subprocess.run(
        ["lake", "env", "lean", "audit_axioms.lean"],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"`lake env lean audit_axioms.lean` failed with code {proc.returncode}")

    raw_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    records: list[str] = []
    for ln in raw_lines:
        if records and ("[" in records[-1] and "]" not in records[-1]):
            records[-1] = records[-1] + " " + ln
        else:
            records.append(ln)

    dep_pat = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_ax_pat = re.compile(r"^'([^']+)' does not depend on any axioms$")

    audited: set[str] = set()
    bad_lines: list[str] = []
    for ln in records:
        m1 = dep_pat.match(ln)
        m2 = no_ax_pat.match(ln)
        if m1:
            thm = m1.group(1)
            axioms = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            extra = axioms - ALLOWED_AXIOMS
            if extra:
                bad_lines.append(f"NON-PURE AXIOMS in {thm}: {sorted(extra)}")
            else:
                audited.add(thm)
        elif m2:
            audited.add(m2.group(1))
        else:
            bad_lines.append(f"STRAY AUDIT OUTPUT: {ln}")

    if bad_lines:
        for b in bad_lines:
            print("  ERROR:", b)
        raise RuntimeError(f"Axiom audit failed with {len(bad_lines)} error(s).")

    missing = expected_set - audited
    extra_thms = audited - expected_set
    if missing or extra_thms:
        raise RuntimeError(
            f"Audited theorem mismatch: missing={sorted(missing)}, unexpected={sorted(extra_thms)}"
        )
    return audited, len(expected_list)


def verify_paper_traceability_symbols(audited: set[str]) -> int:
    print("[5/6] Cross-checking `paper.tex` traceability table symbols against audited set ...")
    tex = PAPER_TEX.read_text(encoding="utf-8")
    tab_match = re.search(
        r"\\label\{tab:traceability\}.*?", tex, flags=re.DOTALL
    )
    tbl_start = tex.find(r"\begin{table}", tex.find(r"\section{Machine-Checked"))
    tbl_end = tex.find(r"\end{table}", tbl_start)
    if tbl_start < 0 or tbl_end < 0 or not tab_match:
        raise RuntimeError("Could not locate traceability table in paper.tex")
    table_body = tex[tbl_start:tbl_end]
    cited = re.findall(r"\\lean\{([A-Za-z0-9_]+)\}", table_body)
    if not cited:
        raise RuntimeError("No \\lean{...} symbols found in traceability table")
    short_audited = {full.split(".")[-1] for full in audited}
    missing = [s for s in cited if s not in short_audited]
    if missing:
        raise RuntimeError(f"Traceability table symbols missing from audit_axioms.lean: {missing}")
    print(f"      Traceability check: {len(cited)}/{len(cited)} table symbols verified in pure-axiom audit (PASS)")
    return len(cited)


def verify_exact_rational_constants() -> None:
    print("[6/6] Running independent exact-rational constant checks ...")
    a = Fraction(7, 8)
    lam = Fraction(5, 13) * (2 + 2 * a - 2 * a**2 + a**4 - Fraction(2, 5) * a**5)
    assert lam == Fraction(212973, 212992), f"lam mismatch: {lam}"
    f_lam = Fraction(15, 26) + Fraction(15, 13) * (
        a - a**2 / 2 - 2 * a**3 / 3 + a**4 / 2 + a**5 / 5 - a**6 / 6
    )
    assert f_lam == Fraction(6814011, 6815744), f"f(lam) mismatch: {f_lam}"
    c_all = Fraction(40, 117) / (lam**3)
    assert c_all == Fraction(29730794415063040, 86939303191301853), f"c_all mismatch: {c_all}"
    assert c_all < Fraction(171, 500)

    # Exact integral of u'(x) * R_76(x) on [1/4, 7/8]
    def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                res[i + j] += pi * qj
        return res

    def poly_int_eval(p: list[Fraction], x0: Fraction, x1: Fraction) -> Fraction:
        return sum(c * (x1 ** (k + 1) - x0 ** (k + 1)) / (k + 1) for k, c in enumerate(p))

    # u'(a) = (10/13)*(1 - a)^3*(1 + a) = (10/13)*(1 - 2a + 0a^2 + 2a^3 - a^4)
    u_prime = [Fraction(10, 13) * c for c in [1, -2, 0, 2, -1]]
    # R76(a) = (76/3046875) * (a - 1) * (3717 - 15632a - 4073a^2 + 6118a^3 + 342a^4)
    r76_poly = poly_mul(
        [Fraction(-76, 3046875), Fraction(76, 3046875)],
        [Fraction(3717), Fraction(-15632), Fraction(-4073), Fraction(6118), Fraction(342)],
    )
    j76_tail = poly_int_eval(poly_mul(u_prime, r76_poly), Fraction(1, 4), Fraction(7, 8))
    H_lam = Fraction(50, 169) + Fraction(100, 507) * (
        a - 3 * a**2 / 2 + 2 * a**3 / 3 + a**4 / 2 - 3 * a**5 / 5 + a**6 / 6
    )
    c_deep = (H_lam - j76_tail) / (lam**3)
    assert c_deep == Fraction(618700761229131776, 1825725367017338913), f"c_deep mismatch: {c_deep}"
    assert c_deep < Fraction(339, 1000) < Fraction(40, 117)

    # Exact theta=3/4 endpoints
    r75_poly = poly_mul(
        [Fraction(-1, 1664), Fraction(1, 1664)],
        [Fraction(143), Fraction(-644), Fraction(-166), Fraction(252), Fraction(15)],
    )
    j75_1 = poly_int_eval(poly_mul(u_prime, r75_poly), Fraction(1, 4), Fraction(1))
    assert j75_1 == Fraction(534209985, 158779572224), f"j75_1 mismatch: {j75_1}"
    u75 = Fraction(40, 117) - j75_1
    assert u75 == Fraction(483744640055, 1429016150016), f"u75 mismatch: {u75}"
    l75 = Fraction(37032827, 64000000) ** 2
    assert Fraction(334821, 1000000) < l75 < u75 < Fraction(338516, 1000000)
    print("      Exact rational constant checks: ALL PASSED (lam78, f(lam78), cAll342, cDeep339, theta75)")


def write_sha256_manifest(all_lean_files: list[Path]) -> Path:
    targets = [
        LEAN_DIR / "lean-toolchain",
        LEAN_DIR / "lakefile.toml",
        LEAN_DIR / "lake-manifest.json",
        UMBRELLA,
        AUDIT_FILE,
        *all_lean_files,
        PUB_DIR / "paper.tex",
        PUB_DIR / "README.md",
        PUB_DIR / "CITATION.cff",
        PUB_DIR / "zenodo_metadata.json",
        PUB_DIR / "verify_all.py",
    ]
    pdf_path = PUB_DIR / "paper.pdf"
    if pdf_path.exists():
        targets.append(pdf_path)
    lines: list[str] = []
    for p in targets:
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        rel = p.relative_to(ROOT).as_posix()
        lines.append(f"{digest}  {rel}")
    out = PUB_DIR / "SHA256SUMS.txt"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all QROMExactConstants Lean 4 proofs & package artifacts.")
    parser.add_argument("--write-manifest", action="store_true", help="Write publication_package/SHA256SUMS.txt")
    args = parser.parse_args()

    print("=== QROMExactConstants Automated Verification Harness (Release v22.1) ===")
    modules = get_registered_modules()
    all_lean_files = get_all_library_files()
    toolchain, mathlib_rev = read_toolchain_info()
    print(
        f"[1/6] Registered Lean 4 modules: {len(modules)} "
        f"(+{len(all_lean_files) - len(modules)} transitive helpers = {len(all_lean_files)} .lean files) "
        f"| Toolchain: {toolchain} | Mathlib: {mathlib_rev[:12]}"
    )

    total_lines, violations = scan_forbidden_tokens(all_lean_files)
    print(f"[2/6] Scanned {total_lines:,} lines across all {len(all_lean_files)} .lean files for forbidden tokens.")
    if violations:
        for v in violations:
            print("  VIOLATION:", v)
        return 1
    print("      Forbidden tokens found: 0 (PASS)")

    env = build_env()
    run_build(env)
    audited, expected_n = run_axiom_audit(env)
    print(f"      Axiom audit: {len(audited)}/{expected_n} unique directives PURE STANDARD AXIOMS (PASS)")

    verify_paper_traceability_symbols(audited)
    verify_exact_rational_constants()

    if args.write_manifest:
        manifest_path = write_sha256_manifest(all_lean_files)
        print(f"      Wrote SHA-256 manifest: {manifest_path}")

    print("=== ALL 6 CHECKS PASSED (100% VERIFIED) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
