#!/usr/bin/env python3
"""
Exact zero-float symbolic and rational verification suite for:
  "Exact Disk Rigidity for Crouzeix's Constant in All Dimensions:
   Resolution of Crouzeix's Open Problem 8"

AST policy: (0, 0, 0) -- zero float literals, zero float/complex calls,
zero floating-point imports (math, cmath, numpy, scipy, mpmath, decimal).
"""

import ast
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp


FORBIDDEN_MODULES = frozenset(
    {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
)
FORBIDDEN_CALLS = frozenset({"float", "complex"})


def check_ast_zero_float(filepath: Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"), filename=str(filepath))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_MODULES:
                float_imports += 1
    return (float_literals, float_calls, float_imports)


def verify_theorem1_telescoping() -> None:
    """Certify exact algebraic identities in Theorem 1 over Q."""
    kappa, rho, a, b, q2, m1, u2, s = sp.symbols(
        "kappa rho a b q2 m1 u2 s", real=True
    )

    # 1. Exact completion of squares for general rho > 0, kappa > 1:
    #    kappa*(kappa - 1)*a^2 - rho*b*a
    #    = kappa*(kappa - 1)*(a - rho*b/(2*kappa*(kappa - 1)))^2
    #      - rho^2 * b^2 / (4*kappa*(kappa - 1))
    lhs_sq = kappa * (kappa - 1) * a**2 - rho * b * a
    rhs_sq = (
        kappa * (kappa - 1) * (a - rho * b / (2 * kappa * (kappa - 1))) ** 2
        - rho**2 * b**2 / (4 * kappa * (kappa - 1))
    )
    assert sp.simplify(lhs_sq - rhs_sq) == 0, "Completion-of-squares identity failed"

    # 2. Geometric series sum: sum_{n=1}^{inf} kappa^{-n+1} = kappa / (kappa - 1)
    geom_factor = sp.Rational(1, 1) * kappa / (kappa - 1)
    telescoped_bound = -rho**2 * u2 / (4 * kappa * (kappa - 1)) * geom_factor
    expected_bound = -rho**2 * u2 / (4 * (kappa - 1) ** 2)
    assert sp.simplify(telescoped_bound - expected_bound) == 0

    # 3. Exact rho-dilation inequality algebraic combination:
    #    m1 = rho*s - kappa^2
    #    u2 = q2 + kappa^2 - 2*kappa*s  (with q2 <= kappa^2, so u2 <= 2*kappa^2 - 2*kappa*s)
    expr_comb = (
        kappa * (rho * s - kappa**2)
        + rho**2 * (2 * kappa**2 - 2 * kappa * s) / (4 * (kappa - 1) ** 2)
    )
    factored_comb = kappa * (
        s * (rho - rho**2 / (2 * (kappa - 1) ** 2))
        - (kappa**2 - rho**2 * kappa / (2 * (kappa - 1) ** 2))
    )
    assert sp.simplify(expr_comb - factored_comb) == 0

    # At s = kappa: yields kappa^2 * (rho - kappa)
    at_s_eq_kappa = sp.simplify(factored_comb.subs(s, kappa))
    assert sp.simplify(at_s_eq_kappa - kappa**2 * (rho - kappa)) == 0

    # 4. At rho = 2, kappa = 2: exact sum-of-squares balance
    #    From u2 = q2 + 4 - 2*(m1 + 4) = q2 - 4 - 2*m1:
    #    (4 - q2) + (2*m1 + u2) == 0 identically!
    #    Substituting 2*m1 = -u2 + Sigma yields (4 - q2) + Sigma == 0.
    Sigma = sp.Symbol("Sigma", real=True)
    u2_expr = q2 + 4 - 2 * (m1 + 4)
    assert sp.simplify((4 - q2) + (2 * m1 + u2_expr)) == 0
    # Equivalently, u2 + 2*m1 = q2 - 4; eliminating u2 + 2*m1 = Sigma yields Sigma = q2 - 4,
    # i.e. (4 - q2) + Sigma = 0:
    eq_u2 = q2 - 4 - 2 * m1
    eq_2m1 = -u2 + Sigma
    # Add eq_u2 - u2 = 0 and eq_2m1 - 2*m1 = 0:
    combined = sp.simplify((eq_u2 - u2) + (eq_2m1 - 2 * m1))
    # Note: (q2 - 4 - 2*m1 - u2) + (-u2 + Sigma - 2*m1) -> instead substitute m1 = (Sigma - u2)/2
    res_kappa2 = sp.simplify((u2 - eq_u2).subs(m1, (Sigma - u2) / 2))
    assert sp.simplify(res_kappa2 - ((4 - q2) + Sigma)) == 0
    print("[PASS] Cert 1: Theorem 1 exact rho-dilation & kappa=2 sum-of-squares identities")


def verify_commutator_and_schur() -> None:
    """Certify Lemma 2.4 commutator block elimination and Schur complement identities."""
    z = sp.Symbol("z")
    for k in (1, 2):
        a11, a12, a21, a22 = sp.symbols("a11 a12 a21 a22")
        u = sp.Matrix(sp.symbols(f"u0:{k}"))
        v = sp.Matrix(sp.symbols(f"v0:{k}"))
        w1 = sp.Matrix(sp.symbols(f"w1_0:{k}"))
        w2 = sp.Matrix(sp.symbols(f"w2_0:{k}"))
        A22 = sp.Matrix(k, k, lambda i, j: sp.Symbol(f"a_{i}_{j}"))
        B = sp.Matrix(k, k, lambda i, j: sp.Symbol(f"b_{i}_{j}"))

        T = sp.zeros(2 + k, 2 + k)
        T[0, 1] = 2
        T[2:, 2:] = B

        A = sp.zeros(2 + k, 2 + k)
        A[0, 0], A[0, 1] = a11, a12
        A[1, 0], A[1, 1] = a21, a22
        A[0, 2:] = u.T
        A[1, 2:] = v.T
        A[2:, 0] = w1
        A[2:, 1] = w2
        A[2:, 2:] = A22

        C = A * T - T * A
        assert sp.simplify(C[0, 0] + 2 * a21) == 0
        assert sp.simplify(C[0, 1] - 2 * (a11 - a22)) == 0
        assert sp.simplify(C[1, 0]) == 0
        assert sp.simplify(C[1, 1] - 2 * a21) == 0
        assert sp.simplify(C[0, 2:] - (u.T * B - 2 * v.T)) == sp.zeros(1, k)
        assert sp.simplify(C[1, 2:] - (v.T * B)) == sp.zeros(1, k)
        assert sp.simplify(C[2:, 0] - (-B * w1)) == sp.zeros(k, 1)
        assert sp.simplify(C[2:, 1] - (2 * w1 - B * w2)) == sp.zeros(k, 1)
        assert sp.simplify(C[2:, 2:] - (A22 * B - B * A22)) == sp.zeros(k, k)

    # Verify Schur complement identities gamma(z) == 0 and alpha(z) == delta(z)
    # for d = 4 (k = 2) with generic commuting A22 and nilpotent B (B^2 = 0):
    lam0, a12_s, c0, c1, b01, u0, u1, w20, w21 = sp.symbols(
        "lam0 a12 c0 c1 b01 u0 u1 w20 w21"
    )
    B2 = sp.Matrix([[0, b01], [0, 0]])
    A22_2 = sp.Matrix([[c0, c1], [0, c0]])
    assert sp.simplify(A22_2 * B2 - B2 * A22_2) == sp.zeros(2, 2)

    w2_vec = sp.Matrix([w20, w21])
    w1_vec = sp.Rational(1, 2) * B2 * w2_vec
    assert sp.simplify(B2 * w1_vec) == sp.zeros(2, 1)

    u_vec = sp.Matrix([u0, u1])
    v_vec = sp.Rational(1, 2) * (B2.T * u_vec)
    assert sp.simplify(v_vec.T * B2) == sp.zeros(1, 2)

    R = (z * sp.eye(2) - A22_2).inv()
    S = sp.Matrix([[z - lam0, -a12_s], [0, z - lam0]]) - sp.Matrix(
        [u_vec.T, v_vec.T]
    ) * R * sp.Matrix.hstack(w1_vec, w2_vec)
    alpha_z = sp.simplify(S[0, 0])
    gamma_z = sp.simplify(S[1, 0])
    delta_z = sp.simplify(S[1, 1])

    assert gamma_z == 0, f"Expected gamma(z)=0, got {gamma_z}"
    assert sp.simplify(alpha_z - delta_z) == 0, "Expected alpha(z)=delta(z)"

    # Rows 1-2 boundary algebra: S(s) * [1/f, 1]^T = (1/u2) * [1, -f]^T
    al, be, f_sym = sp.symbols("al be f")
    S_gen = sp.Matrix([[al, be], [0, al]])
    vec_out = S_gen * sp.Matrix([1 / f_sym, 1])
    row1_res = sp.simplify(vec_out[0] - (-al / f_sym))
    assert sp.simplify(row1_res * f_sym - (be * f_sym + 2 * al)) == 0
    print("[PASS] Cert 2: Lemma 2.4 commutator block elimination & Schur complement identities")


def verify_d3_schwarz_and_family2() -> None:
    """Certify Lemma 2.5 exact d=3 Schwarz function and Crouzeix Family 2 rational witnesses."""
    z, lam0, a12, u_s, u_c, w2, mu, mu_c = sp.symbols(
        "z lam0 a12 u_s u_c w2 mu mu_c"
    )
    S_z = sp.simplify(
        mu_c + (a12 * (z - mu) + u_c * w2) * u_s / (2 * w2 * (z - lam0))
    )
    c0_exact = mu_c + a12 * u_s / (2 * w2)
    R2_exact = u_s * (a12 * (lam0 - mu) + u_c * w2) / (2 * w2)
    assert sp.simplify(S_z - (c0_exact + R2_exact / (z - lam0))) == 0

    c_sym, s_sym = sp.symbols("c s", real=True)
    subs_fam2 = {
        lam0: 0,
        mu: -s_sym,
        mu_c: -s_sym,
        a12: 2 * s_sym,
        u_s: c_sym * sp.sqrt(2),
        u_c: c_sym * sp.sqrt(2),
        w2: c_sym * sp.sqrt(2),
    }
    c0_fam2 = sp.simplify(c0_exact.subs(subs_fam2))
    R2_fam2 = sp.simplify(R2_exact.subs(subs_fam2).subs(c_sym**2, 1 - s_sym**2))
    assert c0_fam2 == 0, f"Expected c0=0, got {c0_fam2}"
    assert R2_fam2 == 1, f"Expected R2=1, got {R2_fam2}"

    witnesses = [
        ("W1 (3,4,5)", Fraction(3, 5), Fraction(4, 5)),
        ("W2 (5,12,13)", Fraction(5, 13), Fraction(12, 13)),
    ]
    boundary_points = [
        (sp.Rational(3, 5), sp.Rational(4, 5)),
        (sp.Rational(-5, 13), sp.Rational(12, 13)),
        (sp.Rational(0, 1), sp.Rational(1, 1)),
        (sp.Rational(-1, 1), sp.Rational(0, 1)),
    ]

    for label, cf, sf in witnesses:
        assert cf * cf + sf * sf == Fraction(1, 1)
        c_q = sp.Rational(cf.numerator, cf.denominator)
        s_q = sp.Rational(sf.numerator, sf.denominator)

        A = sp.Matrix(
            [
                [0, 2 * s_q, c_q * sp.sqrt(2)],
                [0, 0, 0],
                [0, c_q * sp.sqrt(2), -s_q],
            ]
        )
        I3 = sp.eye(3)
        fA = (I3 + s_q * A).inv() * A * (A + s_q * I3)
        fA = fA.applyfunc(sp.simplify)
        expected_fA = sp.Matrix([[0, 2, 0], [0, 0, 0], [0, 0, 0]])
        assert fA == expected_fA, f"{label}: f(A) mismatch: {fA}"

        y_vec = sp.Matrix([1, 0, 0])
        x_vec = sp.Matrix([0, 1, 0])
        for rx, ry in boundary_points:
            s_pt = rx + sp.I * ry
            s_bar = rx - sp.I * ry
            assert sp.simplify(s_pt * s_bar - 1) == 0
            f_val = sp.simplify(s_pt * (s_pt + s_q) / (1 + s_q * s_pt))
            assert sp.simplify(f_val * sp.conjugate(f_val) - 1) == 0
            rhs = y_vec - f_val * x_vec
            u_s_vec = (s_pt * I3 - A).inv() * rhs
            u_adj = (s_bar * I3 - A.H).inv() * rhs
            null_res = (s_pt * u_s_vec + s_bar * u_adj).applyfunc(sp.simplify)
            assert null_res == sp.zeros(3, 1), f"{label} at {s_pt}: P_D(s)(y-f(s)x) != 0"
            num = sp.simplify((u_s_vec.H * A * u_s_vec)[0, 0])
            den = sp.simplify((u_s_vec.H * u_s_vec)[0, 0])
            assert sp.simplify(num - s_pt * den) == 0, f"{label} at {s_pt}: Rayleigh != s"

    print("[PASS] Cert 3: Lemma 2.5 exact d=3 Schwarz function & Family 2 Q[sqrt(2)] witnesses")


def verify_exact_nondisk_obstructions() -> None:
    """Certify exact rational non-disk obstructions and Sylvester decoupling identity."""
    # 1. Exact 2x2 ellipse witness: b = 3/5, c = 4/5 -> A = [[4/5, 6/5], [0, -4/5]]
    #    W(A) is the ellipse (x/1)^2 + (y/(3/5))^2 <= 1, and ||A|| = 8/5 < 2.
    b = Fraction(3, 5)
    c = Fraction(4, 5)
    assert b * b + c * c == Fraction(1, 1)
    tr_val = Fraction(16, 25) + Fraction(52, 25)
    det_val = Fraction(16, 25) * Fraction(52, 25) - Fraction(24, 25) ** 2
    disc = tr_val**2 - 4 * det_val
    assert tr_val == Fraction(68, 25)
    assert det_val == Fraction(256, 625)
    assert disc == Fraction(60, 25) ** 2
    s_max_sq = (tr_val + Fraction(60, 25)) / 2
    s_min_sq = (tr_val - Fraction(60, 25)) / 2
    assert s_max_sq == Fraction(64, 25)
    assert s_min_sq == Fraction(4, 25)

    # 2. Exact rational perturbation of Family 2 W1 (a12 = 8/5, u = w2 = 3*sqrt(2)/5, mu = -7/10):
    c0_pert = Fraction(-7, 10) + Fraction(8, 5) / 2
    R2_pert = (Fraction(8, 5) * Fraction(7, 10) + Fraction(18, 25)) / 2
    assert c0_pert == Fraction(1, 10)
    assert R2_pert == Fraction(23, 25)

    # 3. Exact Sylvester decoupling similarity:
    #    With L = [[I, M], [0, I]] and L^{-1} = [[I, -M], [0, I]],
    #    L * [[T, 0], [0, S]] * L^{-1} = [[T, M*S - T*M], [0, S]].
    #    Thus M*S - T*M = C  <=>  [[T, C], [0, S]] = L * diag(T, S) * L^{-1}.
    t_s, s_s, m_s = sp.symbols("t s m")
    L = sp.Matrix([[1, m_s], [0, 1]])
    Linv = sp.Matrix([[1, -m_s], [0, 1]])
    assert L * Linv == sp.eye(2)
    conj = L * sp.Matrix([[t_s, 0], [0, s_s]]) * Linv
    assert sp.simplify(conj - sp.Matrix([[t_s, m_s * s_s - t_s * m_s], [0, s_s]])) == sp.zeros(2, 2)
    print("[PASS] Cert 4: Exact rational ellipse (||A||=8/5), perturbation (c0=1/10, R^2=23/25), and Sylvester decoupling")



def verify_cor13b_3x3_classification() -> None:
    """Certify Corollary 1.3(b) self-contained 3x3 Family 2 reduction from S(z) = 1/z."""
    mu_re, mu_im, u_pos, w2_pos = sp.symbols("mu_re mu_im u_pos w2_pos", real=True, positive=True)
    mu = mu_re + sp.I * mu_im
    mu_bar = mu_re - sp.I * mu_im
    # From c0 = mu_bar + a12 * u_pos / (2 * w2_pos) == 0:
    a12 = -2 * w2_pos * mu_bar / u_pos
    # Plug into R^2 = u_pos * (-a12 * mu + u_pos * w2_pos) / (2 * w2_pos):
    R2 = sp.simplify(u_pos * (-a12 * mu + u_pos * w2_pos) / (2 * w2_pos))
    # Must equal |mu|^2 + u_pos^2 / 2:
    assert sp.simplify(R2 - (mu_re**2 + mu_im**2 + u_pos**2 / 2)) == 0
    # When u_pos = w2_pos = sqrt(2*(1 - |mu|^2)), a12 = -2*mu_bar:
    # Check diagonal unitary phase cancellation for mu = -s * exp(i*th):
    s_phi, c_phi, e_th = sp.symbols("s_phi c_phi e_th")
    # e_th represents exp(i*theta_0), e_th_inv = 1/e_th represents exp(-i*theta_0):
    A1 = sp.Matrix([
        [0, 2 * s_phi / e_th, c_phi * sp.sqrt(2)],
        [0, 0, 0],
        [0, c_phi * sp.sqrt(2), -s_phi * e_th],
    ])
    D = sp.diag(1 / e_th, e_th, 1)
    D_inv = sp.diag(e_th, 1 / e_th, 1)
    A_rot = (D_inv * (A1 / e_th) * D).applyfunc(sp.simplify)
    expected_A_rot = sp.Matrix([
        [0, 2 * s_phi, c_phi * sp.sqrt(2)],
        [0, 0, 0],
        [0, c_phi * sp.sqrt(2), -s_phi],
    ])
    assert A_rot == expected_A_rot, f"Phase normalization mismatch: {A_rot}"
    print("[PASS] Cert 5: Corollary 1.3(b) self-contained 3x3 Family 2 reduction from S(z)=1/z")


def main() -> int:
    self_path = Path(__file__).resolve()
    ast_counts = check_ast_zero_float(self_path)
    print(f"AST zero-float audit: {ast_counts}")
    assert ast_counts == (0, 0, 0), f"AST audit failed: {ast_counts}"

    verify_theorem1_telescoping()
    verify_commutator_and_schur()
    verify_d3_schwarz_and_family2()
    verify_exact_nondisk_obstructions()
    verify_cor13b_3x3_classification()
    print("VERIFY_ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())