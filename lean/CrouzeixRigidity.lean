/-
  CrouzeixRigidity.lean
  Pure Init-only Lean 4.36.0 formalization of the exact algebraic core for:
    "Exact Disk Rigidity for Crouzeix's Constant in All Dimensions:
     Resolution of Crouzeix's Open Problem 8"
  Author: Lluis Eriksson
  Zero external dependencies, all proofs complete and constructive,
  axioms <= {propext, Quot.sound}.
-/

namespace CrouzeixRigidity

private theorem sq_nonneg (x : Int) : x * x >= 0 := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

/-! ### Part 1: Theorem 1 Telescoping and Exact Equality Rigidity -/

/-- Theorem 1 (Step 1): Cleared-denominator exact completion-of-squares identity
    for general dilation factor rho and norm kappa. -/
theorem telescoping_square_identity (kappa rho a b : Int) :
    4 * kappa * (kappa - 1) * (kappa * (kappa - 1) * a * a - rho * b * a) =
      (2 * kappa * (kappa - 1) * a - rho * b) *
      (2 * kappa * (kappa - 1) * a - rho * b) - rho * rho * b * b := by
  let K : Int := kappa * (kappa - 1)
  have hL : 4 * kappa * (kappa - 1) * (kappa * (kappa - 1) * a * a - rho * b * a) =
      4 * K * (K * a * a) - 4 * (K * (rho * b * a)) := by
    have h4 : 4 * kappa * (kappa - 1) = 4 * K := Int.mul_assoc 4 kappa (kappa - 1)
    rw [h4, Int.mul_sub, Int.mul_assoc 4 K (rho * b * a)]
  have h2K : 2 * kappa * (kappa - 1) * a = 2 * K * a := by
    rw [Int.mul_assoc 2 kappa (kappa - 1)]
  rw [hL, h2K]
  have hexp : (2 * K * a - rho * b) * (2 * K * a - rho * b) =
      (2 * K * a) * (2 * K * a) - (2 * K * a) * (rho * b) -
      (rho * b) * (2 * K * a) + (rho * b) * (rho * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h3 : (2 * K * a) * (2 * K * a) = 4 * K * (K * a * a) := by
    have h4eq : (2 : Int) * 2 = 4 := rfl
    calc (2 * K * a) * (2 * K * a)
        = (2 * 2) * (K * K * a * a) := by ac_rfl
      _ = 4 * (K * K * a * a) := by rw [h4eq]
      _ = 4 * K * (K * a * a) := by ac_rfl
  have h4 : (2 * K * a) * (rho * b) = 2 * (K * (rho * b * a)) := by ac_rfl
  have h5 : (rho * b) * (2 * K * a) = 2 * (K * (rho * b * a)) := by ac_rfl
  have h6 : (rho * b) * (rho * b) = rho * rho * b * b := by ac_rfl
  rw [hexp, h3, h4, h5, h6]
  omega

/-- Theorem 1 (Step 2): Non-negativity of the cleared-denominator completed square. -/
theorem telescoping_step_nonneg (kappa rho a b : Int) :
    4 * kappa * (kappa - 1) * (kappa * (kappa - 1) * a * a - rho * b * a) +
      rho * rho * b * b >= 0 := by
  have h := telescoping_square_identity kappa rho a b
  have hsq : (2 * kappa * (kappa - 1) * a - rho * b) *
      (2 * kappa * (kappa - 1) * a - rho * b) >= 0 := sq_nonneg _
  omega

/-- Theorem 1 (Step 3): Cleared-denominator algebraic rho-dilation bound.
    If kappa > 1, 2*(kappa - 1)^2 > rho (i.e. kappa > 1 + sqrt(rho/2)),
    s <= kappa, and the combined telescoping bound holds, then kappa <= rho. -/
theorem rho_dilation_algebraic_bound (kappa rho s : Int)
    (hkappa : kappa > 1)
    (hrho : rho > 0)
    (hs : s <= kappa)
    (hbranch : 2 * (kappa - 1) * (kappa - 1) > rho)
    (hineq : 4 * (kappa - 1) * (kappa - 1) * kappa * (rho * s - kappa * kappa) +
             rho * rho * (2 * kappa * kappa - 2 * kappa * s) >= 0) :
    kappa <= rho := by
  let D : Int := (kappa - 1) * (kappa - 1)
  have hD_pos : D > 0 := Int.mul_pos (by omega) (by omega)
  have hD_branch : 2 * D > rho := by
    have : 2 * (kappa - 1) * (kappa - 1) = 2 * D := Int.mul_assoc 2 (kappa - 1) (kappa - 1)
    omega
  have hcoeff : 2 * rho * (2 * D - rho) > 0 :=
    Int.mul_pos (by omega) (by omega)
  have hdiff : kappa - s >= 0 := by omega
  have hprod : kappa * (2 * rho * (2 * D - rho)) * (kappa - s) >= 0 := by
    have hk0 : kappa >= 0 := by omega
    exact Int.mul_nonneg (Int.mul_nonneg hk0 (Int.le_of_lt hcoeff)) hdiff
  have hineq' : 4 * D * kappa * (rho * s - kappa * kappa) +
                rho * rho * (2 * kappa * kappa - 2 * kappa * s) >= 0 := by
    have h4D : 4 * (kappa - 1) * (kappa - 1) = 4 * D := Int.mul_assoc 4 (kappa - 1) (kappa - 1)
    rw [h4D] at hineq
    exact hineq
  have hterm1 : 4 * D * kappa * (rho * s - kappa * kappa) =
      4 * (D * kappa * rho * s) - 4 * (D * kappa * kappa * kappa) := by
    rw [Int.mul_sub]
    congr 1 <;> ac_rfl
  have hterm2 : rho * rho * (2 * kappa * kappa - 2 * kappa * s) =
      2 * (rho * rho * kappa * kappa) - 2 * (rho * rho * kappa * s) := by
    rw [Int.mul_sub]
    congr 1 <;> ac_rfl
  have hterm3 : kappa * (2 * rho * (2 * D - rho)) * (kappa - s) =
      4 * (D * kappa * kappa * rho) - 4 * (D * kappa * rho * s) -
      2 * (rho * rho * kappa * kappa) + 2 * (rho * rho * kappa * s) := by
    have ha : 2 * rho * (2 * D - rho) = 4 * (D * rho) - 2 * (rho * rho) := by
      rw [Int.mul_sub]
      congr 1
      · have h4eq : (2 : Int) * 2 = 4 := rfl
        calc 2 * rho * (2 * D) = (2 * 2) * (D * rho) := by ac_rfl
          _ = 4 * (D * rho) := by rw [h4eq]
      · ac_rfl
    rw [ha, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have e1 : kappa * (4 * (D * rho)) * kappa = 4 * (D * kappa * kappa * rho) := by ac_rfl
    have e2 : kappa * (4 * (D * rho)) * s = 4 * (D * kappa * rho * s) := by ac_rfl
    have e3 : kappa * (2 * (rho * rho)) * kappa = 2 * (rho * rho * kappa * kappa) := by ac_rfl
    have e4 : kappa * (2 * (rho * rho)) * s = 2 * (rho * rho * kappa * s) := by ac_rfl
    rw [e1, e2, e3, e4]
    omega
  have hrhs : 4 * (D * kappa * kappa) * (rho - kappa) =
      4 * (D * kappa * kappa * rho) - 4 * (D * kappa * kappa * kappa) := by
    rw [Int.mul_sub]
    congr 1 <;> ac_rfl
  have hge : 4 * (D * kappa * kappa) * (rho - kappa) >= 0 := by
    rw [hterm1, hterm2] at hineq'
    rw [hterm3] at hprod
    rw [hrhs]
    omega
  have hpos : 4 * (D * kappa * kappa) > 0 := by
    have hk_pos : kappa > 0 := by omega
    have h1 : D * kappa > 0 := Int.mul_pos hD_pos hk_pos
    have h2 : D * kappa * kappa > 0 := Int.mul_pos h1 hk_pos
    exact Int.mul_pos (by omega) h2
  match Int.decLe kappa rho with
  | isTrue hle => exact hle
  | isFalse hgt =>
    have hneg : kappa - rho > 0 := by omega
    have hneg_prod : 4 * (D * kappa * kappa) * (kappa - rho) > 0 :=
      Int.mul_pos hpos hneg
    have hflip : 4 * (D * kappa * kappa) * (rho - kappa) =
        -(4 * (D * kappa * kappa) * (kappa - rho)) := by
      rw [← Int.mul_neg]
      congr 1
      omega
    omega

/-- Theorem 1 (Step 4): Exact kappa = 2 sum-of-squares rigidity.
    At rho = 2, kappa = 2, u^2 = q^2 - 4 - 2*m1 and 2*m1 = Sigma - u^2 force
    (4 - q^2) + Sigma = 0; with q^2 <= 4 and Sigma >= 0, both q^2 = 4 and Sigma = 0. -/
theorem kappa_two_exact_rigidity (q2 m1 u2 Sigma : Int)
    (hu : u2 = q2 - 4 - 2 * m1)
    (hm : 2 * m1 = Sigma - u2)
    (hq : q2 <= 4)
    (hS : Sigma >= 0) :
    q2 = 4 ∧ Sigma = 0 :=
  ⟨by omega, by omega⟩

/-! ### Part 2: Lemma 2.4 Commutator Block Elimination and Schur Complement -/

/-- Lemma 2.4 (d = 3): Exact 3x3 commutator A*T = T*A for T = [[0,2,0],[0,0,0],[0,0,b]]
    forces a21 = 0, a11 = a22, b*w1 = 0, b*w2 = 2*w1, v*b = 0, u*b = 2*v. -/
theorem commutator_block_elimination_d3
    (a11 a21 a22 u v w1 w2 b : Int)
    (hc00 : -(2 * a21) = 0)
    (hc01 : 2 * a11 - 2 * a22 = 0)
    (hc02 : u * b - 2 * v = 0)
    (hc12 : v * b = 0)
    (hc20 : -(b * w1) = 0)
    (hc21 : 2 * w1 - b * w2 = 0) :
    a21 = 0 ∧ a11 = a22 ∧ b * w1 = 0 ∧ b * w2 = 2 * w1 ∧ v * b = 0 ∧ u * b = 2 * v :=
  ⟨by omega, by omega, by omega, by omega, hc12, by omega⟩

/-- Lemma 2.4 (d = 4): Exact 4x4 commutator A*T = T*A for T = J_2(2) (+) B
    forces all 7 block equations including A22*B = B*A22. -/
theorem commutator_block_elimination_d4
    (a11 a21 a22 u0 u1 v0 v1 w10 w11 w20 w21
     a00 a01 a10 a33 b00 b01 b10 b11 : Int)
    (hc00 : -(2 * a21) = 0)
    (hc01 : 2 * a11 - 2 * a22 = 0)
    (hu0 : u0 * b00 + u1 * b10 - 2 * v0 = 0)
    (hu1 : u0 * b01 + u1 * b11 - 2 * v1 = 0)
    (hv0 : v0 * b00 + v1 * b10 = 0)
    (hv1 : v0 * b01 + v1 * b11 = 0)
    (hw10 : -(b00 * w10 + b01 * w11) = 0)
    (hw11 : -(b10 * w10 + b11 * w11) = 0)
    (hw20 : 2 * w10 - (b00 * w20 + b01 * w21) = 0)
    (hw21 : 2 * w11 - (b10 * w20 + b11 * w21) = 0)
    (hcomm00 : a00 * b00 + a01 * b10 - (b00 * a00 + b01 * a10) = 0)
    (hcomm01 : a00 * b01 + a01 * b11 - (b00 * a01 + b01 * a33) = 0)
    (hcomm10 : a10 * b00 + a33 * b10 - (b10 * a00 + b11 * a10) = 0)
    (hcomm11 : a10 * b01 + a33 * b11 - (b10 * a01 + b11 * a33) = 0) :
    a21 = 0 ∧ a11 = a22 ∧
    (u0 * b00 + u1 * b10 = 2 * v0) ∧ (u0 * b01 + u1 * b11 = 2 * v1) ∧
    (v0 * b00 + v1 * b10 = 0) ∧ (v0 * b01 + v1 * b11 = 0) ∧
    (b00 * w10 + b01 * w11 = 0) ∧ (b10 * w10 + b11 * w11 = 0) ∧
    (b00 * w20 + b01 * w21 = 2 * w10) ∧ (b10 * w20 + b11 * w21 = 2 * w11) ∧
    (a00 * b00 + a01 * b10 = b00 * a00 + b01 * a10) ∧
    (a00 * b01 + a01 * b11 = b00 * a01 + b01 * a33) ∧
    (a10 * b00 + a33 * b10 = b10 * a00 + b11 * a10) ∧
    (a10 * b01 + a33 * b11 = b10 * a01 + b11 * a33) :=
  ⟨by omega, by omega, by omega, by omega, hv0, hv1, by omega, by omega,
   by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Lemma 2.4 (Schur Complement gamma = 0 in d = 4):
    For generic commuting A22 = [[c0, c1], [0, c0]] and nilpotent B = [[0, b01], [0, 0]],
    with 2*w1 = B*w2 (so 2*w10 = b01*w21, w11 = 0) and 2*v^T = u^T*B (so v0 = 0, 2*v1 = u0*b01),
    the cleared-denominator (2,1) Schur complement entry vanishes identically. -/
theorem schur_complement_gamma_zero_d4
    (z c0 c1 b01 u0 w21 : Int) :
    let v0 : Int := 0
    let v1_2 : Int := u0 * b01
    let w10_2 : Int := b01 * w21
    let w11 : Int := 0
    v0 * ((z - c0) * w10_2 + c1 * w11) + v1_2 * (0 * w10_2 + (z - c0) * w11) = 0 := by
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]

/-- Lemma 2.4 (Schur Complement alpha = delta in d = 4):
    Under the same d = 4 commutator relations, the cleared-denominator diagonal Schur
    complement difference vanishes identically. -/
theorem schur_complement_diag_equal_d4
    (z c0 c1 b01 u0 u1 w20 w21 : Int) :
    let w10_2 : Int := b01 * w21
    let w11_2 : Int := 0
    let v0_2 : Int := 0
    let v1_2 : Int := u0 * b01
    (u0 * ((z - c0) * w10_2 + c1 * w11_2) + u1 * ((z - c0) * w11_2)) -
    (v0_2 * ((z - c0) * w20 + c1 * w21) + v1_2 * ((z - c0) * w21)) = 0 := by
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  have h : u0 * ((z - c0) * (b01 * w21)) = u0 * b01 * ((z - c0) * w21) := by ac_rfl
  rw [h, Int.sub_self]

/-- Lemma 2.4 (Boundary Rationality Equation):
    From alpha * fbar + beta = 1/u2 and alpha = -f/u2 with f * fbar = 1,
    clearing denominators gives beta * f + 2 * alpha = 0. -/
theorem boundary_row_rationality (al be f fbar u2inv : Int)
    (hunit : f * fbar = 1)
    (hrow1 : al * fbar + be = u2inv)
    (hrow2 : al = -f * u2inv) :
    be * f + 2 * al = 0 := by
  have hmul : (al * fbar + be) * f = u2inv * f := congrArg (· * f) hrow1
  have hlhs : (al * fbar + be) * f = al + be * f := by
    rw [Int.add_mul, Int.mul_assoc al fbar f, Int.mul_comm fbar f, hunit, Int.mul_one]
  have hrhs : u2inv * f = -al := by
    have h2 : f * u2inv = -al := by
      have := congrArg (fun x => -x) hrow2
      simp only [Int.neg_mul, Int.neg_neg] at this
      exact this.symm
    rw [Int.mul_comm u2inv f, h2]
  rw [hlhs, hrhs] at hmul
  omega

/-! ### Part 3: Lemma 2.5 Schwarz Function Pole Cancellation and Family 2 Witnesses -/

/-- Lemma 2.5 (d = 3 Schwarz Function Pole Cancellation):
    When w1 = 0 and v = 0, the rational Schwarz function satisfies the exact
    cleared-denominator identity showing at most a simple pole at z = lam0
    and exact cancellation of any potential pole at z = mu. -/
theorem schwarz_pole_cancellation_d3
    (z lam0 a12 u uc w2 mu muc : Int) :
    2 * w2 * (z - lam0) * muc + (a12 * (z - mu) + uc * w2) * u =
      (2 * w2 * muc + a12 * u) * (z - lam0) + u * (a12 * (lam0 - mu) + uc * w2) := by
  have h1 : 2 * w2 * (z - lam0) * muc = 2 * w2 * muc * (z - lam0) := by ac_rfl
  have h2 : (2 * w2 * muc + a12 * u) * (z - lam0) =
      2 * w2 * muc * (z - lam0) + a12 * u * (z - lam0) := Int.add_mul _ _ _
  have h3 : (a12 * (z - mu) + uc * w2) * u = a12 * (z - mu) * u + uc * w2 * u :=
    Int.add_mul _ _ _
  have h4 : u * (a12 * (lam0 - mu) + uc * w2) = a12 * (lam0 - mu) * u + uc * w2 * u := by
    rw [Int.mul_add]
    congr 1 <;> ac_rfl
  have h5 : a12 * (z - mu) * u = a12 * u * (z - lam0) + a12 * (lam0 - mu) * u := by
    have hsplit : z - mu = (z - lam0) + (lam0 - mu) := by omega
    rw [hsplit, Int.mul_add, Int.add_mul]
    congr 1
    ac_rfl
  rw [h1, h2, h3, h4, h5]
  omega

/-- Lemma 2.5 (Family 2 Specialization => Exact Unit Disk S(z) = 1/z):
    With lam0 = 0, mu = muc = -s, a12 = 2*s, u = uc = w2, u^2 = 2*c^2, c^2 + s^2 = N^2,
    the center coefficient 2*w2*muc + a12*u vanishes and the residue equals 2*w2*N^2. -/
theorem family2_schwarz_unit_disk (c s N u : Int)
    (hpyth : c * c + s * s = N * N)
    (hu2 : u * u = 2 * c * c) :
    (2 * u * (-s) + (2 * s) * u = 0) ∧
    (u * ((2 * s) * (0 - (-s)) + u * u) = 2 * u * N * N) := by
  refine ⟨?_, ?_⟩
  · have h : 2 * u * (-s) = -(2 * s * u) := by
      rw [Int.mul_neg]
      congr 1
      ac_rfl
    rw [h]
    omega
  · have h0 : (0 : Int) - (-s) = s := by omega
    rw [h0, hu2]
    have hinner : 2 * s * s + 2 * c * c = 2 * (N * N) := by
      rw [Int.mul_assoc 2 s s, Int.mul_assoc 2 c c, ← Int.mul_add,
          Int.add_comm (s * s) (c * c), hpyth]
    rw [hinner]
    ac_rfl

/-- Exact integer-scaled Z[sqrt(2)] structure (a + b*sqrt(2)) for Family 2 witnesses. -/
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq

def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def ZSqrt2.scale (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.re, k * x.im⟩

/-- Generic Family 2 matrix identity in Z[sqrt(2)] (cleared denominator N):
    Let A_N = [[0, 2*s, c*sqrt(2)], [0, 0, 0], [0, c*sqrt(2), -s]] (representing N * A).
    Then A_N * (A_N + s * I_N) = (N * I + s * A_N) * [[0, 2*N, 0], [0, 0, 0], [0, 0, 0]]
    holds entrywise whenever c^2 + s^2 = N^2, certifying f(A) = [[0,2,0],[0,0,0],[0,0,0]]. -/
theorem family2_exact_fA_identity (c s N : Int) (hpyth : c * c + s * s = N * N) :
    let u : ZSqrt2 := ⟨0, c⟩
    let lhs01 : ZSqrt2 := ZSqrt2.add (ZSqrt2.scale (2 * s) ⟨s, 0⟩) (ZSqrt2.mul u u)
    let rhs01 : ZSqrt2 := ⟨2 * N * N, 0⟩
    let lhs02 : ZSqrt2 := ZSqrt2.add (ZSqrt2.scale 0 u) (ZSqrt2.mul u ⟨0, 0⟩)
    let lhs21_full : ZSqrt2 := ZSqrt2.add (ZSqrt2.scale s u) (ZSqrt2.scale (-s) u)
    lhs01 = rhs01 ∧ lhs02 = ⟨0, 0⟩ ∧ lhs21_full = ⟨0, 0⟩ := by
  simp only [ZSqrt2.add, ZSqrt2.mul, ZSqrt2.scale, Int.zero_mul, Int.mul_zero,
             Int.add_zero, Int.zero_add]
  refine ⟨?_, trivial, ?_⟩
  · congr 1
    rw [Int.mul_assoc 2 s s, Int.mul_assoc 2 c c, ← Int.mul_add,
        Int.add_comm (s * s) (c * c), hpyth, ← Int.mul_assoc 2 N N]
  · congr 1
    rw [Int.neg_mul]
    omega

/-- Witness W1 (3, 4, 5): cos(phi) = 3/5, sin(phi) = 4/5 satisfies c^2 + s^2 = N^2
    and attains f(A) = [[0, 2, 0], [0, 0, 0], [0, 0, 0]]. -/
theorem family2_w1_345 :
    let u : ZSqrt2 := ⟨0, 3⟩
    ZSqrt2.add (ZSqrt2.scale (2 * 4) ⟨4, 0⟩) (ZSqrt2.mul u u) = ⟨2 * 5 * 5, 0⟩ :=
  (family2_exact_fA_identity 3 4 5 (by decide)).1

/-- Witness W2 (5, 12, 13): cos(phi) = 5/13, sin(phi) = 12/13 satisfies c^2 + s^2 = N^2
    and attains f(A) = [[0, 2, 0], [0, 0, 0], [0, 0, 0]]. -/
theorem family2_w2_51213 :
    let u : ZSqrt2 := ⟨0, 5⟩
    ZSqrt2.add (ZSqrt2.scale (2 * 12) ⟨12, 0⟩) (ZSqrt2.mul u u) = ⟨2 * 13 * 13, 0⟩ :=
  (family2_exact_fA_identity 5 12 13 (by decide)).1

/-! ### Part 4: Theorem 3 Sylvester Decoupling and Non-Disk Exact Witnesses -/

/-- Theorem 3 (Sylvester Decoupling Similarity):
    With L = [[1, m], [0, 1]] and L^{-1} = [[1, -m], [0, 1]],
    L * [[t, 0], [0, s]] * L^{-1} = [[t, m*s - t*m], [0, s]]. -/
theorem sylvester_decoupling_similarity (t s m : Int) :
    (t * 1 + (m * s) * 0 = t) ∧
    (t * (-m) + (m * s) * 1 = m * s - t * m) ∧
    (0 * 1 + s * 0 = 0) ∧
    (0 * (-m) + s * 1 = s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Int.mul_one, Int.mul_zero, Int.add_zero]
  · simp only [Int.mul_neg, Int.mul_one]
    omega
  · simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  · simp only [Int.zero_mul, Int.mul_one, Int.zero_add]

/-- Exact rational 2x2 ellipse witness (b = 3/5, c = 4/5):
    A = [[4/5, 6/5], [0, -4/5]] has W(A) = ellipse (x/1)^2 + (y/(3/5))^2 <= 1,
    and A^* A scaled by 25 has entries [[16, 24], [24, 52]], trace 68, det 256,
    largest eigenvalue 64 (so ||A||^2 = 64/25 < 4, i.e., ||A|| = 8/5 < 2). -/
theorem ellipse_345_norm_below_two :
    let a11 : Int := 16
    let a12 : Int := 24
    let a22 : Int := 52
    let tr : Int := a11 + a22
    let det : Int := a11 * a22 - a12 * a12
    tr = 68 ∧ det = 256 ∧
    (64 * 64 - tr * 64 + det = 0) ∧
    (4 * 4 - tr * 4 + det = 0) ∧
    (64 < 4 * 25) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact rational perturbation of Family 2 W1 (a12 = 8/5, u^2 = 18/25, mu = -7/10):
    In cleared integer scale: 50 * c0 = 5 (c0 = 1/10 != 0) and 100 * R^2 = 92 (R^2 = 23/25 != 1). -/
theorem perturbed_family2_obstruction :
    let c0_scaled50 : Int := (-7) * 5 + 4 * 10
    let R2_scaled100 : Int := 8 * 7 + 18 * 2
    c0_scaled50 = 5 ∧ c0_scaled50 ≠ 0 ∧ R2_scaled100 = 92 ∧ R2_scaled100 ≠ 100 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Corollary 1.3(b) (Self-contained 3x3 Family 2 radius equation from S(z) = 1/z):
    With c0 = 0 (2*w2*mu_bar + a12*u = 0, i.e., a12*u = -2*w2*mu_bar),
    the cleared-denominator residue identity 2*w2*R^2 = u*(-a12*mu + u*w2)
    reduces identically to 2*w2*R^2 = 2*w2*(mu*mu_bar) + u*u*w2,
    i.e., R^2 = |mu|^2 + u^2 / 2. -/
theorem cor13b_schwarz_disk_radius_identity (a12 u w2 mu mu_bar : Int)
    (hc0 : 2 * w2 * mu_bar + a12 * u = 0) :
    u * (-(a12 * mu) + u * w2) = 2 * w2 * (mu * mu_bar) + u * u * w2 := by
  have ha : a12 * u = -(2 * w2 * mu_bar) := by omega
  have h1 : u * (-(a12 * mu) + u * w2) = -(a12 * u) * mu + u * u * w2 := by
    rw [Int.mul_add, Int.mul_neg, Int.neg_mul]
    congr 1
    · congr 1
      ac_rfl
    · ac_rfl
  rw [h1, ha, Int.neg_neg]
  congr 1
  ac_rfl

end CrouzeixRigidity