#!/usr/bin/env python3
"""
Strict AST hygiene auditor for verify_c10c_v1.py and verify_c10c_v2.py.

Enforces zero-float, zero-true-division, zero-assert, zero-banned-import,
and mandatory strict JSON parse_float/parse_constant guards on BOTH verifiers,
plus bans `fractions`, `re`, and `ast` on V2 for strict code-path orthogonality.
"""
import ast
import sys
from pathlib import Path

BASE_BANNED_IMPORTS = {
    "math",
    "cmath",
    "decimal",
    "float",
    "numpy",
    "scipy",
    "mpmath",
    "sympy",
    "ctypes",
    "subprocess",
    "urllib",
    "http",
    "socket",
    "random",
    "statistics",
}

V2_EXTRA_BANNED = {"fractions", "re", "ast"}


def audit_script(path: Path, is_v2: bool) -> list[str]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    violations: list[str] = []
    banned = set(BASE_BANNED_IMPORTS)
    if is_v2:
        banned.update(V2_EXTRA_BANNED)

    has_parse_float = False
    has_parse_constant = False

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            violations.append(f"line {node.lineno}: ast.Assert forbidden")
        elif isinstance(node, ast.Div):
            violations.append(f"line {node.lineno}: ast.Div (/) forbidden")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(
                    f"line {node.lineno}: float/complex literal {node.value!r} forbidden"
                )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex", "eval", "exec"):
                violations.append(f"line {node.lineno}: call to {node.func.id}() forbidden")
            if isinstance(node.func, ast.Attribute) and node.func.attr in ("loads", "load"):
                kw_names = {kw.arg for kw in node.keywords}
                if "parse_float" in kw_names:
                    has_parse_float = True
                if "parse_constant" in kw_names:
                    has_parse_constant = True
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in banned:
                    violations.append(f"line {node.lineno}: banned import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in banned:
                violations.append(f"line {node.lineno}: banned from-import {node.module!r}")

    if not has_parse_float:
        violations.append("missing strict JSON parse_float guard")
    if not has_parse_constant:
        violations.append("missing strict JSON parse_constant guard")
    return violations


def main() -> int:
    here = Path(__file__).resolve().parent
    targets = [
        (here.joinpath("verify_c10c_v1.py"), False),
        (here.joinpath("verify_c10c_v2.py"), True),
    ]
    failed = False
    for path, is_v2 in targets:
        errs = audit_script(path, is_v2)
        label = "V2 (zero-fractions/math/re/ast)" if is_v2 else "V1 (zero-float/math)"
        if errs:
            failed = True
            print(f"[FAIL] {path.name} ({label}): {len(errs)} violation(s)")
            for e in errs:
                print(f"  - {e}")
        else:
            print(f"[PASS] {path.name} ({label}): 0 violations (0 floats, 0 /, 0 asserts, strict JSON)")
    if failed:
        return 1
    print("AST_AUDIT_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
