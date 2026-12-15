#!/usr/bin/env python3
"""
Pytest verification and adversarial negative-control suite for:
  "Exact Disk Rigidity for Crouzeix's Constant in All Dimensions:
   Resolution of Crouzeix's Open Problem 8"
"""

import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp


REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFY_DIR = REPO_ROOT / "verify"
LEAN_DIR = REPO_ROOT / "lean"

sys.path.insert(0, str(VERIFY_DIR))
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_policy_and_negative_control(tmp_path: Path) -> None:
    """Confirm verify_zero_float.py is AST (0,0,0) and detector catches violations."""
    target = VERIFY_DIR / "verify_zero_float.py"
    assert vzf.check_ast_zero_float(target) == (0, 0, 0)

    bad_script = tmp_path / "bad_float_sample.py"
    bad_script.write_text(
        "import math\nx = 1.5\ny = float(2)\n", encoding="utf-8"
    )
    counts = vzf.check_ast_zero_float(bad_script)
    assert counts == (1, 1, 1), f"Adversarial detector failed: {counts}"


def test_verify_zero_float_runs_cleanly() -> None:
    proc = subprocess.run(
        [sys.executable, str(VERIFY_DIR / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr + proc.stdout
    assert "AST zero-float audit: (0, 0, 0)" in proc.stdout
    assert "VERIFY_ZERO_FLOAT_ALL_PASS" in proc.stdout


def test_hp_check_runs_cleanly() -> None:
    proc = subprocess.run(
        [sys.executable, str(VERIFY_DIR / "hp_check.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr + proc.stdout
    assert "HP_ALL_PASS" in proc.stdout


def test_negative_control_commutator_violation_breaks_schur() -> None:
    """Adversarial control: violating 2*w1 = B*w2 breaks gamma(z)=0 and alpha(z)=delta(z)."""
    z = sp.Symbol("z")
    B2 = sp.Matrix([[0, 2], [0, 0]])
    A22 = sp.Matrix([[1, 3], [0, 1]])
    u_vec = sp.Matrix([1, 2])
    v_vec = sp.Rational(1, 2) * (B2.T * u_vec)  # [0, 1]
    w2_vec = sp.Matrix([1, 1])
    # Adversarial perturbation: add (0, 1) to w1 so B*w1 != 0 and 2*w1 != B*w2
    w1_bad = sp.Rational(1, 2) * B2 * w2_vec + sp.Matrix([0, 1])
    R = (z * sp.eye(2) - A22).inv()
    S = sp.Matrix([[z, -2], [0, z]]) - sp.Matrix([u_vec.T, v_vec.T]) * R * sp.Matrix.hstack(
        w1_bad, w2_vec
    )
    assert sp.simplify(S[1, 0]) != 0, "Perturbed w1 should break gamma(z)=0"
    assert sp.simplify(S[0, 0] - S[1, 1]) != 0, "Perturbed w1 should break alpha(z)=delta(z)"


def test_negative_control_w1_nonzero_obstruction() -> None:
    """Adversarial control: if B*w1=0, B*w2=2*w1, w1!=0, then w1 + c*w2 = 0 has no solution."""
    c = sp.Symbol("c")
    B = sp.Matrix([[0, 2], [0, 0]])
    w2 = sp.Matrix([0, 1])
    w1 = sp.Rational(1, 2) * B * w2  # [1, 0] != 0
    assert B * w1 == sp.zeros(2, 1)
    assert B * w2 == 2 * w1
    # Applying B to w1 + c*w2 gives 2*c*w1 = 0 => c = 0 => w1 = 0, contradiction!
    sol = sp.solve(list(w1 + c * w2), [c])
    assert sol == [], f"Expected no solution, got {sol}"


def test_negative_control_perturbed_family2_fails_nullity() -> None:
    """Adversarial control: perturbing mu=-4/5 to -7/10 breaks P_D(s)(y - f(s)x) = 0."""
    mp.mp.dps = 30
    c = mp.mpf(3) / 5
    s_orig = mp.mpf(4) / 5
    mu_pert = -mp.mpf(7) / 10
    A_pert = mp.matrix(
        [
            [0, 2 * s_orig, c * mp.sqrt(2)],
            [0, 0, 0],
            [0, c * mp.sqrt(2), mu_pert],
        ]
    )
    I3 = mp.eye(3)
    y_vec = mp.matrix([[1], [0], [0]])
    x_vec = mp.matrix([[0], [1], [0]])
    z = (mp.mpf(3) + 4j) / 5
    zb = mp.conj(z)
    fz = z * (z + s_orig) / (1 + s_orig * z)
    rhs = y_vec - fz * x_vec
    u = (z * I3 - A_pert) ** (-1) * rhs
    u_adj = (zb * I3 - A_pert.H) ** (-1) * rhs
    P_vec = (z * u + zb * u_adj) / (2 * mp.pi)
    residual = mp.sqrt(mp.re((P_vec.H * P_vec)[0, 0]))
    assert residual > mp.mpf("0.008"), f"Expected strict violation, got {residual}"


def test_negative_control_sector_atom_strict_positivity() -> None:
    """Adversarial control: for orthonormal x, y and |f(inf)| = 1, ||y - f(inf)*x||^2 = 2."""
    theta = sp.Symbol("theta", real=True)
    f_inf = sp.exp(sp.I * theta)
    y_vec = sp.Matrix([1, 0])
    x_vec = sp.Matrix([0, 1])
    diff = y_vec - f_inf * x_vec
    norm_sq = sp.simplify((diff.H * diff)[0, 0])
    assert norm_sq == 2
    for alpha in (sp.pi / 6, sp.pi / 4, sp.pi / 3, sp.pi / 2):
        atom_energy = sp.simplify((alpha / sp.pi) * norm_sq)
        assert atom_energy > 0


def test_negative_control_pythagorean_ellipses_strict_deficit() -> None:
    """Verify exact ||A|| = 1 + b < 2 across three Pythagorean ellipses."""
    triples = [(3, 4, 5), (5, 12, 13), (8, 15, 17)]
    for b_num, c_num, den in triples:
        b = Fraction(b_num, den)
        c = Fraction(c_num, den)
        assert b * b + c * c == 1
        # A = [[c, 2b], [0, -c]] => A^* A = [[c^2, 2bc], [2bc, c^2 + 4b^2]]
        tr = 2 * c * c + 4 * b * b
        det = c**4
        # Exact eigenvalues of A^* A are (1 + b)^2 and (1 - b)^2!
        lam_max = (1 + b) ** 2
        lam_min = (1 - b) ** 2
        assert lam_max + lam_min == tr
        assert lam_max * lam_min == det
        assert lam_max < 4


def test_negative_control_kappa_above_two_infeasible() -> None:
    """Adversarial control: for rho = 2 and any rational kappa > 2, telescoping inequality fails."""
    for kappa in (Fraction(21, 10), Fraction(5, 2), Fraction(3, 1)):
        # From Theorem 1: u^2 * (1 - 1/(kappa - 1)^2) <= kappa^2 * (2 - kappa)
        lhs_coeff = 1 - Fraction(1, 1) / (kappa - 1) ** 2
        rhs = kappa**2 * (2 - kappa)
        assert lhs_coeff > 0
        assert rhs < 0


def test_lean_source_has_no_forbidden_tokens() -> None:
    """Verify Lean 4.36.0 source contains zero sorry/admit/native_decide/axiom."""
    lean_text = (LEAN_DIR / "CrouzeixRigidity.lean").read_text(encoding="utf-8")
    for forbidden in ("sorry", "admit", "native_decide", "\naxiom "):
        assert forbidden not in lean_text, f"Forbidden token {forbidden!r} found in Lean file"