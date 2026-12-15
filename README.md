# Exact Disk Rigidity for Crouzeix's Constant in Every Finite Dimension: Resolution of Crouzeix's Open Problem 8

**Author:** Lluis Eriksson  
**License:** MIT  

## Overview

This repository contains the paper and multi-layer verification suite resolving **Open Problem 8** from Michel Crouzeix (2016), *Some constants related to numerical ranges*, SIAM J. Matrix Anal. Appl. 37(1):420-442 (Section 11, p. 21):

> **Theorem (Global Disk Rigidity).** For every nonempty proper open convex domain $\Omega \subsetneq \mathbb{C}$ (bounded or unbounded, with no boundary regularity assumptions) and every integer $d \ge 2$,
> $$C(\Omega, d) = 2 \iff \Omega \text{ is a bounded open disk.}$$

As an immediate corollary, every matrix $A \in M_d(\mathbb{C})$ ($d \ge 2$) achieving $\psi(A) = 2$ has a closed disk as its numerical range $W(A)$, removing the a priori disk hypothesis from Crouzeix's classification of $3 \times 3$ extremizers (Lemma 10.2 of Crouzeix 2016).

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Complete self-contained mathematical paper.
- `verify/verify_zero_float.py`: AST `(0, 0, 0)` exact zero-float symbolic and rational verifier (`sympy` / `fractions.Fraction`).
- `verify/hp_check.py`: 50-digit multiprecision `mpmath` verification of Family 2 extremizers, double-layer mass identities on disks, sectors $S_{\pi/4}, S_{\pi/6}$, and the strip $S_0$, plus perturbed non-disk obstructions.
- `tests/test_crouzeix_op8.py`: `pytest -W error` test suite with 10 checks including 6 adversarial negative controls and AST fault injection.
- `lean/CrouzeixRigidity.lean` and `lean/AuditAxioms.lean`: 18 constructive pure-`Init` Lean 4.36.0 theorems (`-DwarningAsError=true`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, zero choice/sorry).

## Verification Scope

The complex-analytic and functional-theoretic steps (Caratheodory boundary extension, Blaschke selection, Montel's theorem, double-layer integral limits, and Riemann map Fourier pullback) are proved by hand in `paper/main.tex`. All exact algebraic core identities (Theorem 2.1 completion-of-squares and $\kappa = 2$ balance, Lemma 3.3 commutator block elimination and Schur-complement cancellation, Lemma 3.4 $d = 3$ Schwarz function pole cancellation, Lemma 4.1 Sylvester decoupling, exact $\mathbb{Q}[\sqrt{2}]$ Pythagorean witnesses W1 and W2, and non-disk rational obstructions) are independently certified across Python exact arithmetic, 50-digit `mpmath`, adversarial `pytest`, and Lean 4.36.0.

## Reproduction

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
cd lean && lake build CrouzeixRigidity && lake env lean AuditAxioms.lean
```