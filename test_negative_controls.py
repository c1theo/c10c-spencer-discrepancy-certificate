#!/usr/bin/env python3
"""
Hostile Negative Controls Suite (16 planted-error attacks) for C_10c WR #7.

Every single negative control MUST be strictly rejected (exit code != 0) by BOTH
verify_c10c_v1.py AND verify_c10c_v2.py under isolated mode `python -B -O -I -S`.
"""
import copy
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V1 = HERE.joinpath("verify_c10c_v1.py")
V2 = HERE.joinpath("verify_c10c_v2.py")
CERT_SRC = HERE.joinpath("cert_c10c_col2026.json")
DATA_SRC = HERE.joinpath("data")


def run_verifier(script: Path, cert_path: Path) -> tuple[int, str]:
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", "-S", str(script), str(cert_path)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    out = (proc.stdout + "\n" + proc.stderr).strip().splitlines()
    summary = out[-1] if out else f"rc={proc.returncode}"
    return proc.returncode, summary


def make_case(tmp: Path, name: str, mutate_fn=None, raw_text: str | None = None, tamper_file: str | None = None) -> Path:
    cdir = tmp.joinpath(name)
    cdir.mkdir(parents=True, exist_ok=True)
    ddir = cdir.joinpath("data")
    shutil.copytree(DATA_SRC, ddir)
    if tamper_file is not None:
        fpath = ddir.joinpath(tamper_file)
        b = bytearray(fpath.read_bytes())
        b[10] ^= 1
        fpath.write_bytes(bytes(b))
    cpath = cdir.joinpath("cert.json")
    if raw_text is not None:
        cpath.write_text(raw_text, encoding="utf-8")
    else:
        obj = json.loads(CERT_SRC.read_text(encoding="utf-8"))
        if mutate_fn is not None:
            mutate_fn(obj)
        cpath.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
    return cpath


def main() -> int:
    base_text = CERT_SRC.read_text(encoding="utf-8")
    cases = [
        ("NC01_overtight_C_minus_1e8", lambda o: o.__setitem__("C", [269666008, 100000000]), None, None),
        ("NC02_C_equals_incumbent", lambda o: o.__setitem__("C", [269668845, 100000000]), None, None),
        ("NC03_T_too_small_for_switch", lambda o: o.__setitem__("T", [5474937000, 1000000000]), None, None),
        ("NC04_T_exceeds_b", lambda o: (o.__setitem__("T", [551, 100]), o.__setitem__("C", [269668844, 100000000])), None, None),
        ("NC05_beta_too_small_band9", lambda o: o["e_bands"][9].__setitem__("beta", [10791400, 10**12]), None, None),
        ("NC06_beta_too_large_band9", lambda o: o["e_bands"][9].__setitem__("beta", [10850000, 10**12]), None, None),
        ("NC07_beta_negative", lambda o: o["e_bands"][0].__setitem__("beta", [-1, 10**6]), None, None),
        ("NC08_beta_ge_v_lo", lambda o: o["e_bands"][0].__setitem__("beta", [538041777, 10**10]), None, None),
        ("NC09_e_band_gap", lambda o: o["e_bands"][4].__setitem__("e_hi", [59, 10000]), None, None),
        ("NC10_e_band_short_left", lambda o: o["e_bands"][0].__setitem__("e_lo", [-84, 1000]), None, None),
        ("NC11_e_band_short_right", lambda o: o["e_bands"][-1].__setitem__("e_hi", [84, 1000]), None, None),
        ("NC12_gamma_inflated", lambda o: o.__setitem__("gamma", [221779724, 1000000000]), None, None),
        ("NC13_H_shrunk_violates_L", lambda o: o.__setitem__("H", [40933919000000, 10**13]), None, None),
        ("NC14_tampered_P19Data_1bit", None, None, "P19Data.lean"),
        ("NC15_tampered_A269673Data_1bit", None, None, "A269673Data.lean"),
        ("NC16_json_float_injection", None, base_text.replace('"tail_deg": 10', '"tail_deg": 10.0'), None),
        ("NC17_json_NaN_injection", None, base_text.replace('"tail_deg": 10', '"tail_deg": NaN'), None),
        ("NC18_wrong_schema", lambda o: o.__setitem__("schema", "fake_v1"), None, None),
    ]

    passed = 0
    with tempfile.TemporaryDirectory(prefix="c10c_nc_") as td:
        tmp = Path(td)
        for name, mut, raw_t, tamper in cases:
            cpath = make_case(tmp, name, mut, raw_t, tamper)
            rc1, s1 = run_verifier(V1, cpath)
            rc2, s2 = run_verifier(V2, cpath)
            if rc1 == 0 or rc2 == 0:
                print(f"[FAIL] {name}: V1(rc={rc1})={s1} | V2(rc={rc2})={s2}")
                return 1
            passed += 1
            print(f"  [REJECTED {passed:2d}/{len(cases)}] {name} | V1: {s1} | V2: {s2}")

    print(f"\nALL {passed}/{len(cases)} NEGATIVE CONTROLS STRICTLY REJECTED BY BOTH V1 AND V2!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
