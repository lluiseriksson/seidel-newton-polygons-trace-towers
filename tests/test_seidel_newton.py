import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "scripts" / "verify_seidel_newton.py"
sys.path.insert(0, str(ROOT / "scripts"))
import verify_seidel_newton as v  # noqa: E402


def test_full_verifier_runs_and_is_zero_float_ast_clean():
    proc = subprocess.run([sys.executable, str(VERIFIER)], capture_output=True, text=True, check=True)
    assert "ZERO-FLOAT AST-CLEAN VERIFICATION PASSED" in proc.stdout
    report = json.loads((ROOT / "data" / "verification_report.json").read_text(encoding="utf-8"))
    assert report["ast_audit"] == {"float_constants": 0, "float_calls": 0, "ast_div": 0}
    assert report["total_exact_assertions"] >= 5000


def test_adversarial_2adic_rigidity_contrast():
    # N=5 (1 mod 4) forbids mu=3 (3 mod 4), but N=7 (3 mod 4) ALLOWS mu=3 (e.g. C_7)
    A5_c5 = v.seidel_A(5, [(i, (i + 1) % 5) for i in range(5)])
    G5 = [[(3 if i == j else 0) - A5_c5[i][j] for j in range(5)] for i in range(5)]
    assert v.v_p(v.det_int(G5), 2) == 1
    A7_c7 = v.seidel_A(7, [(i, (i + 1) % 7) for i in range(7)])
    G7 = [[(3 if i == j else 0) - A7_c7[i][j] for j in range(7)] for i in range(7)]
    assert v.det_int(G7) == 0


def test_adversarial_odd_prime_breakdown_at_composite_k12_k15_k20():
    # Confirm odd-part collapses to 1 at k=12 (2^2*3), k=15 (3*5), k=20 (2^2*5),
    # while surviving as 3 at k=18 (2*3^2)!
    assert v.lambda_odd(9) == 3
    assert v.lambda_odd(12) == 1
    assert v.lambda_odd(15) == 1
    assert v.lambda_odd(18) == 3
    assert v.lambda_odd(20) == 1
    # Explicit witness C_4 + C_5 (N=9 = 0 mod 3) breaks 3 | (Tr(A^12) - 9^12)!
    edges = [(i, (i + 1) % 4) for i in range(4)] + [(4 + i, 4 + (i + 1) % 5) for i in range(5)]
    A = v.seidel_A(9, edges)
    assert (v.tr_pow_int(A, 12) - pow(9, 12)) % 3 != 0


def test_adversarial_eisenstein_antisymmetry_creates_slope_one_third():
    # Unlike real Z and Gaussian Z[i] (where even N forces v_p >= 1/e),
    # Eisenstein 3 | N breaks slope 1/2 at j = 3 via x^3 - 3x^2 + 3!
    A3 = [[(1, 0)] * 3 for _ in range(3)]
    A3[0][1] = (0, 1)
    A3[1][0] = (-1, -1)
    cp = v.charpoly_zw(A3)
    assert cp == [1, -3, 0, 3]
    assert v.v_p(cp[3], 3) == 1  # strictly below ceil(3/2) = 2!


def test_adversarial_d5_d6_unique_mod24_survivor_exact_factorization():
    # f(x) = (x - 3)^2 (x^2 + 2x - 9) = x^4 - 4x^3 - 12x^2 + 72x - 81
    for x in range(-10, 11):
        lhs = (x - 3) ** 2 * (x * x + 2 * x - 9)
        rhs = x**4 - 4 * x**3 - 12 * x**2 + 72 * x - 81
        assert lhs == rhs
    assert v.quartic_disc(-4, -12, 72, -81) == 0
    # Survives mod 24 trace-3, killed by 16 nmid (-81) and 64 nmid (-3388)
    assert (-456) % 24 == 0
    assert (-81) % 16 != 0
    assert (-3388) % 64 != 0


def test_adversarial_path_span_disjoint_union_identity():
    # For M_t = P_{2t+1} + P_{2t-1} (N = 4t), verify walk-count difference mod 4
    for t in range(1, 6):
        L = 2 * t - 1
        # compute W_s(P_{L+2}) and W_s(P_L)
        def walks(n, S):
            vec = [1] * n
            out = [sum(vec)]
            for _ in range(S):
                vec = [(vec[i - 1] if i > 0 else 0) + (vec[i + 1] if i + 1 < n else 0) for i in range(n)]
                out.append(sum(vec))
            return out
        w1 = walks(L + 2, 2 * t)
        w2 = walks(L, 2 * t)
        for s in range(1, 2 * t):
            assert (w1[s] - w2[s]) == (1 << (s + 1))
            assert (w1[s] + w2[s]) % 4 == 0
        assert (w1[2 * t] - w2[2 * t]) == (1 << (2 * t + 1)) - 2
        assert (w1[2 * t] + w2[2 * t]) % 4 == 2
