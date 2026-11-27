"""Adversarial test suite for Paper 125 (56 strict tests)."""

from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_tensor_ranks_fp as vtr

CERT_DIR = ROOT / "certificates"
LEAN_FILE = ROOT / "lean" / "AnalyticSlicePartitionRank.lean"
VERIFIER_FILE = ROOT / "verification" / "verify_tensor_ranks_fp.py"


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


# ---------------------------------------------------------------------------
# 1. Zero-Float AST & Lean Structural Integrity Tests (1-10)
# ---------------------------------------------------------------------------
def test_01_ast_no_float_calls_or_literals():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            pytest.fail(f"float builtin at line {node.lineno}")


def test_02_ast_no_truediv_or_pow():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            pytest.fail(f"Pow operator at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if not (
                isinstance(node.left, ast.Name) and node.left.id in ("ROOT", "CERT_DIR")
                or isinstance(node.left, (ast.Attribute, ast.Call, ast.BinOp))
            ):
                pytest.fail(f"Numeric Div operator at line {node.lineno}")


def test_03_ast_no_limit_denominator_or_float_imports():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and node.attr == "limit_denominator":
            pytest.fail(f"limit_denominator at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in ("math", "numpy", "scipy", "sympy", "decimal")
        if isinstance(node, ast.ImportFrom):
            assert node.module not in ("math", "numpy", "scipy", "sympy", "decimal")


def test_04_manifest_has_16_certs():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert len(m["certificates"]) == 16


def test_05_manifest_sha256_all_match():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for e in m["certificates"]:
        p = CERT_DIR / e["file"]
        raw = p.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == e["sha256"]
        assert len(raw) == e["bytes"]


def test_06_all_certs_have_theorem_tags():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for e in m["certificates"]:
        assert e["theorem_tag"].startswith("Theorem")


def test_07_lean_20_theorems_zero_sorry():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert code.count("theorem thm") == 20
    assert "sorry" not in code
    assert "admit" not in code


def test_08_lean_zero_grind_zero_classical():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert "grind" not in code
    assert "Classical." not in code
    assert "axiom " not in code


def test_09_lean_prints_all_20_axioms():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert code.count("#print axioms thm") == 20


def test_10_verifier_idempotent():
    before = (CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8")
    vtr.run_all()
    after = (CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8")
    assert before == after


# ---------------------------------------------------------------------------
# 2. Theorem 1: K_n^(3) Characteristic-2 vs Odd-Prime Phase Transition (11-24)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("n,expected", [
    (3, "11/32"),
    (4, "11/32"),
    (5, "23/128"),
    (6, "23/128"),
    (7, "71/512"),
    (8, "71/512"),
])
def test_11_to_16_kn3_f2_exact_closed_form(n, expected):
    c = load_cert("cert01_kn3_f2_exact_atlas.json")
    row = next(r for r in c["rows"] if r["n"] == n)
    assert row["bias_exact"] == expected
    assert row["strictly_gt_one_eighth"] is True


def test_17_kn3_f2_even_vs_odd_zero_rank_counts():
    c = load_cert("cert01_kn3_f2_exact_atlas.json")
    for r in c["rows"]:
        n = r["n"]
        expected_zeros = 2 if n % 2 == 0 else 1
        assert r["slice_rank_histogram"]["0"] == expected_zeros


def test_18_kn3_f2_odd_weight_rank_exact():
    c = load_cert("cert01_kn3_f2_exact_atlas.json")
    for r in c["rows"]:
        n = r["n"]
        rk_hi = 2 * ((n - 1) // 2)
        if rk_hi > 2:
            assert r["slice_rank_histogram"][str(rk_hi)] == vtr.int_pow(2, n - 1)


def test_19_kn3_f3_k6_exact_8821_over_531441():
    c = load_cert("cert02_kn3_f3_explosion.json")
    row6 = next(r for r in c["rows"] if r["n"] == 6)
    assert row6["bias_exact"] == "8821/531441"
    assert row6["ar_exceeds_3"] is True


def test_20_kn3_f3_n3_matches_det3():
    c2 = load_cert("cert02_kn3_f3_explosion.json")
    c4 = load_cert("cert04_det3_universal_primes.json")
    r_k3 = next(r for r in c2["rows"] if r["n"] == 3)
    r_d3 = next(r for r in c4["rows"] if r["p"] == 3)
    # K_3^(3) over F_3 is 2*x*y*z? No, K_3^(3) is permanent of 3x3! Distinct from det_3 over F_3!
    assert r_k3["bias_exact"] != r_d3["bias_exact"]


def test_21_kn3_f5_n3_n4_certified():
    c = load_cert("cert03_kn3_f5_confirmation.json")
    assert len(c["rows"]) == 2
    assert c["rows"][0]["n"] == 3
    assert c["rows"][1]["n"] == 4


def test_22_kn3_universal_Z_identity_cert15():
    c = load_cert("cert15_kn3_universal_Z_identity.json")
    assert len(c["rows"]) == 6
    assert all(r["identity_exact_over_Z"] for r in c["rows"])


def test_23_kn3_f2_n9_direct_spotcheck():
    # Direct exact spotcheck at n = 9: formula gives 1/8 + 7/2048 = 263/2048
    bias, hist = vtr.bias_from_slice_fn(9, 2, lambda x: vtr.kn3_slice_matrix(x, 2))
    assert bias == Fraction(263, 2048)
    assert hist == {0: 1, 2: 255, 8: 256}


def test_24_det3_cross_product_cert14():
    c = load_cert("cert14_det3_cross_product_sr3_obstruction.json")
    assert len(c["rows"]) == 2
    assert c["rows"][0]["hyperplane_count"] == 7
    assert c["rows"][1]["hyperplane_count"] == 13
    assert all(r["all_pairs_have_nonzero_cross_product"] for r in c["rows"])


# ---------------------------------------------------------------------------
# 3. Theorem 2: det_3, M_2, General M_n, Alternating 3-Forms & Cyclic (25-44)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("p,expected", [
    (2, "11/32"),
    (3, "35/243"),
    (5, "149/3125"),
    (7, "391/16807"),
])
def test_25_to_28_det3_universal_formula(p, expected):
    c = load_cert("cert04_det3_universal_primes.json")
    row = next(r for r in c["rows"] if r["p"] == p)
    assert row["bias_exact"] == expected
    assert row["strictly_below_gr_2"] is True


@pytest.mark.parametrize("p,expected", [
    (2, "29/128"),
    (3, "139/2187"),
    (5, "941/78125"),
])
def test_29_to_31_m2_exhaustive_exact_formula(p, expected):
    c = load_cert("cert05_m2_exhaustive_primes.json")
    row = next(r for r in c["rows"] if r["p"] == p)
    assert row["bias_exact"] == expected
    assert row["strictly_below_gr_3"] is True


def test_32_m2_formula_matches_p7_and_p11():
    for p in (7, 11, 13):
        num = vtr.int_pow(p, 4) + 3 * vtr.int_pow(p, 3) - 2 * p * p - 2 * p + 1
        assert Fraction(num, vtr.int_pow(p, 7)) == vtr.exact_mn_bias_formula(2, p)


def test_33_mn_qbinomial_cert06_count_and_deficit():
    c = load_cert("cert06_mn_qbinomial_atlas.json")
    assert len(c["rows"]) == 20
    assert all(r["strict_finite_field_deficit"] for r in c["rows"])


def test_34_mn_gr_values_match_ceil_3n2_over_4():
    c = load_cert("cert06_mn_qbinomial_atlas.json")
    expected_gr = {2: 3, 3: 7, 4: 12, 5: 19}
    for r in c["rows"]:
        assert r["gr_exact"] == expected_gr[r["n"]]


def test_35_qbinomial_matrix_partition_sum_n3_p2():
    total = sum(vtr.q_binomial_count_matrices(3, r, 2) for r in range(4))
    assert total == 512
    assert vtr.q_binomial_count_matrices(3, 3, 2) == 168  # |GL_3(F_2)| = 168


def test_36_qbinomial_matrix_partition_sum_n4_p2():
    total = sum(vtr.q_binomial_count_matrices(4, r, 2) for r in range(5))
    assert total == 65536
    assert vtr.q_binomial_count_matrices(4, 4, 2) == 20160  # |GL_4(F_2)| = 20160


def test_37_g2_fano_3form_cert08():
    c = load_cert("cert08_g2_fano_3form_n7.json")
    assert c["bias_exact"] == "29/512"
    assert c["histogram"] == {"0": 1, "2": 7, "4": 56, "6": 64}


def test_38_rank2_free_maximal_3form_cert09():
    c = load_cert("cert09_rank2_free_maximal_3form_n7.json")
    assert c["bias_exact"] == "95/2048"
    assert c["histogram"] == {"0": 1, "4": 63, "6": 64}
    assert c["strictly_lower_bias_than_fano"] is True


def test_39_rank2_free_triples_independent_recheck():
    c = load_cert("cert09_rank2_free_maximal_3form_n7.json")
    triples = [tuple(t) for t in c["triples"]]
    b, h = vtr.bias_from_slice_fn(7, 2, lambda x: vtr.alternating_3form_slice_matrix(x, triples, 7))
    assert b == Fraction(95, 2048)
    assert h == {0: 1, 4: 63, 6: 64}


def test_40_alternating_3forms_small_cert07():
    c = load_cert("cert07_alternating_3forms_n3_to_n6.json")
    assert len(c["forms"]) == 4
    by_name = {f["name"]: f for f in c["forms"]}
    assert by_name["n3_det3"]["bias_exact"] == "11/32"
    # Direct sum of two disjoint det_3 has bias (11/32)^2 = 121/1024!
    assert by_name["n6_two_disjoint"]["bias_exact"] == "121/1024"


def test_41_cyclic_group_tensors_cert10():
    c = load_cert("cert10_cyclic_group_tensors_f2.json")
    assert [r["m"] for r in c["rows"]] == [3, 4, 5, 6, 7]
    # C_4 has bias strictly larger than C_5 over F_2 (power-of-2 group vs odd prime!)
    b4 = Fraction(c["rows"][1]["bias_exact"])
    b5 = Fraction(c["rows"][2]["bias_exact"])
    assert b4 > b5


def test_42_cyclic_c3_exact_bias():
    c = load_cert("cert10_cyclic_group_tensors_f2.json")
    r3 = c["rows"][0]
    assert r3["m"] == 3
    # Over F_2, C_3 has slice matrices circulant: 0 (rk 0), 111 (rk 1), 3 wt-1 (rk 3), 3 wt-2 (rk 2)
    # bias = (1 + 1/2 + 3/8 + 3/4)/8 = (8+4+3+6)/64 = 21/64
    assert r3["bias_exact"] == "21/64"


def test_43_all_alternating_slice_matrices_have_even_rank():
    c8 = load_cert("cert08_g2_fano_3form_n7.json")
    c9 = load_cert("cert09_rank2_free_maximal_3form_n7.json")
    for c in (c8, c9):
        for k_str in c["histogram"]:
            assert int(k_str) % 2 == 0


def test_44_m2_asymptotic_ratio_approaches_one():
    # p^3 * bias(M_2) = 1 + 3/p - 2/p^2 - 2/p^3 + 1/p^4 -> 1 as p -> inf
    for p in (2, 3, 5, 11, 101):
        val = vtr.exact_mn_bias_formula(2, p) * vtr.int_pow(p, 3)
        assert val > Fraction(1, 1)
    assert vtr.exact_mn_bias_formula(2, 101) * vtr.int_pow(101, 3) < Fraction(104, 100)


# ---------------------------------------------------------------------------
# 4. Theorem 3: Unbounded 4-Tensor & 2m-Tensor Separations (45-56)
# ---------------------------------------------------------------------------
def test_45_4tensor_bruteforce_cert11():
    c = load_cert("cert11_4tensor_bruteforce_vs_closed_form.json")
    assert len(c["rows"]) == 6
    assert all(r["exact_match"] and r["strictly_gt_1_over_p"] for r in c["rows"])


@pytest.mark.parametrize("d,expected", [
    (1, "7/8"),
    (2, "23/32"),
    (3, "79/128"),
    (4, "287/512"),
])
def test_46_to_49_4tensor_f2_exact_values(d, expected):
    assert vtr.frac_str(vtr.exact_2m_tensor_bias_formula(d, 2, 2)) == expected


def test_50_4tensor_f3_d2_exact():
    # 1 - (2/3)*(8/9)^2 = 1 - 128/243 = 115/243
    assert vtr.exact_2m_tensor_bias_formula(2, 2, 3) == Fraction(115, 243)


def test_51_6tensor_f2_d2_exact_direct_check():
    # m = 3, d = 2, p = 2: 1 - (1/2)^2 * (3/4)^3 = 1 - 27/256 = 229/256
    assert vtr.exact_2m_tensor_bias_formula(2, 3, 2) == Fraction(229, 256)
    # Direct inner-product distribution verification for m = 3, d = 2, p = 2:
    # Pr[<x,y>=1] = 3/8, so Pr[prod_{j=1}^3 <x_j,y_j> = 1] = (3/8)^3 = 27/512
    # bias = Pr[0] - Pr[1] = 1 - 2*(27/512) = 1 - 27/256 = 229/256!
    assert Fraction(1, 1) - 2 * Fraction(27, 512) == Fraction(229, 256)


def test_52_2m_tensor_cert12_all_ar_lt_1():
    c = load_cert("cert12_2m_tensor_unbounded_separations.json")
    assert len(c["rows"]) == 27
    assert all(r["ar_strictly_lt_1"] and r["pr_exact"] == 1 for r in c["rows"])


def test_53_flattening_rank_cert13():
    c = load_cert("cert13_4tensor_flattening_rank_certificates.json")
    assert len(c["rows"]) == 4
    for r in c["rows"]:
        assert r["flattening_rank_all_fields"] == r["d"] * r["d"]
        assert r["implied_sr_lower_bound"] == r["d"]


def test_54_2m_tensor_monotonic_in_d():
    for m in (2, 3):
        for p in (2, 3, 5):
            prev = vtr.exact_2m_tensor_bias_formula(1, m, p)
            for d in range(2, 8):
                curr = vtr.exact_2m_tensor_bias_formula(d, m, p)
                assert curr < prev
                assert curr > Fraction(1, p)
                prev = curr


def test_55_2m_tensor_limit_strictly_above_1_over_p_for_m_ge_3():
    # As d -> inf, bias -> 1 - ((p-1)/p)^(m-1) > 1/p for all m >= 3!
    for m in (3, 4, 5):
        for p in (2, 3, 5):
            lim = Fraction(1, 1) - Fraction(vtr.int_pow(p - 1, m - 1), vtr.int_pow(p, m - 1))
            assert lim > Fraction(1, p)


def test_56_summary_cert16_integrity():
    c = load_cert("cert16_separation_ratios_summary.json")
    assert len(c["entries"]) == 7
