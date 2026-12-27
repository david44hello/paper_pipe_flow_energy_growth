-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
import PipePeakGrowth.Proofs.LongWave
import PipePeakGrowth.Proofs.Nonlinear

/-!
# Main Theorems (Compared Statements)

*Worst-Case Energy Growth in Linearized Pipe Flow Proven to Scale as the Reynolds Number Squared*

- `theorem_1_1` (Theorem 1.1): Uniform velocity semigroup decay (1.2), matching two-sided peak
  kinetic energy gain (1.3), and matching two-sided imaginary-axis resolvent norm (1.4) on both
  the infinite pipe `𝔻 × ℝ` and all periodic pipes `𝔻 × ℝ/(bℤ)` with `b ≥ 1`.
- `theorem_1_2` (Theorem 1.2): Global unique real strong solutions of the perturbed no-slip
  Navier--Stokes equations (1.1) and exponential decay (1.5) for solenoidal `H¹₀` initial data
  of norm at most `ε ν⁴`, with absolute constants uniform in pipe length `b ≥ 1` and the line.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set
open scoped NNReal

/-- **Theorem 1.1** (`thm:linear`, partial proof):
    Given `hCWZ : CWZGoelInputs` (eight positive constants with `K0 ≥ 1` only; no estimates),
    `hPDE : StandardPDEInputs hCWZ` (textbook PDE facts plus 7 assumed linear paper-step fields),
    and `hCh : ChandlerInputs`, there exist constants `c, C, ν_* > 0` depending only on the given
    input records (not on `ν` or the pipe length) such that on the infinite circular pipe and on
    every periodic pipe of axial length `b ≥ 1`, for every viscosity `0 < ν ≤ ν_*`, the linearized
    Hagen--Poiseuille operator `ℒ_ν` generates a `C₀`-semigroup `S_ν(t)` with imaginary-axis
    resolvent `R(iτ) = (iτ - ℒ_ν)⁻¹` satisfying:
    - `(1.2)` `‖S_ν(t)‖_{ℋ → ℋ} ≤ C ν⁻¹ exp(-c ν t)` for all `t ≥ 0`;
    - `(1.3)` `c ν⁻² ≤ sup_{t ≥ 0} ‖S_ν(t)‖_{ℋ → ℋ}² ≤ C ν⁻²`;
    - `(1.4)` `c ν⁻² ≤ ‖(-ℒ_ν)⁻¹‖_{ℋ → ℋ} ≤ sup_{τ ∈ ℝ} ‖(iτ - ℒ_ν)⁻¹‖_{ℋ → ℋ} ≤ C ν⁻²`. -/
theorem theorem_1_1
    (hCWZ : CWZGoelInputs) (hPDE : StandardPDEInputs hCWZ) (hCh : ChandlerInputs) :
    ∃ c C νStar : ℝ, 0 < c ∧ 0 < C ∧ 0 < νStar ∧
      ∀ (P : Pipe) (ν : ℝ), 0 < ν → ν ≤ νStar →
        ∃ (S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P)
          (R : ℝ → SolenoidalSpace P →L[ℂ] SolenoidalSpace P),
          IsSemigroup P ν S ∧
          (∀ τ : ℝ, IsResolvent P ν (Complex.I * (τ : ℂ)) (R τ)) ∧
          (∀ t : ℝ≥0, ‖S t‖ ≤ C * ν⁻¹ * Real.exp (-(c * ν * (t : ℝ)))) ∧
          BddAbove (Set.range fun t : ℝ≥0 => ‖S t‖ ^ 2) ∧
          c * ν ^ (-2 : ℝ) ≤ (⨆ t : ℝ≥0, ‖S t‖ ^ 2) ∧
          (⨆ t : ℝ≥0, ‖S t‖ ^ 2) ≤ C * ν ^ (-2 : ℝ) ∧
          BddAbove (Set.range fun τ : ℝ => ‖R τ‖) ∧
          c * ν ^ (-2 : ℝ) ≤ ‖R 0‖ ∧
          ‖R 0‖ ≤ (⨆ τ : ℝ, ‖R τ‖) ∧
          (⨆ τ : ℝ, ‖R τ‖) ≤ C * ν ^ (-2 : ℝ) :=
  theorem_1_1_linear hCWZ hPDE hCh

/-- **Theorem 1.2** (`thm:nonlinear`, partial proof, projected velocity only):
    Given `hCWZ : CWZGoelInputs` (eight positive constants with `K0 ≥ 1` only),
    `hPDE : StandardPDEInputs hCWZ` (includes 7 assumed linear paper-step fields),
    `hNL : NonlinearPDEInputs` (5 assumed Section 2/8 paper-step fields; 12 assumed fields total),
    and `hCh : ChandlerInputs`, there exist constants `ε, c, C, ν_* > 0` depending only on the
    given input records (not on `ν` or the pipe length) such that on the infinite circular pipe
    and on every periodic pipe of axial length `b ≥ 1`, for every `0 < ν ≤ ν_*`, every real
    solenoidal no-slip initial datum `u_in ∈ H¹₀ ∩ ℋ` with `‖u_in‖_{H¹} ≤ ε ν⁴` gives a global
    strong solution `u` of the projected perturbed Navier--Stokes equations (1.1), unique among
    real-valued global strong solutions, continuous in `H¹₀ ∩ ℋ` and locally square-integrable
    in `H²`, satisfying the weighted decay estimate `(1.5)`:
    `sup_{t ≥ 0} exp(c ν t) (ν ‖u(t)‖₂ + ν^{5/3} ‖u(t)‖_{H¹}) + ν^{13/6} ‖exp(c ν t) u‖_{L²_t H²} ≤ C ‖u_in‖_{H¹}`.
    (Pressure reconstruction and uniqueness up to functions of time are not stated in Lean.) -/
theorem theorem_1_2
    (hCWZ : CWZGoelInputs) (hPDE : StandardPDEInputs hCWZ)
    (hNL : NonlinearPDEInputs) (hCh : ChandlerInputs) :
    ∃ ε c C νStar : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 0 < νStar ∧
      ∀ (P : Pipe) (ν : ℝ), 0 < ν → ν ≤ νStar →
        ∀ u_in : Velocity P,
          Solenoidal u_in → IsRealField P u_in → InH10 P u_in →
          normH1 P u_in ≤ ε * ν ^ (4 : ℕ) →
          ∃ u : ℝ≥0 → Velocity P,
            IsStrongNSSol P ν u_in u ∧
            (∀ u' : ℝ≥0 → Velocity P, IsStrongNSSol P ν u_in u' → u' = u) ∧
            BddAbove (Set.range fun t : ℝ≥0 =>
              Real.exp (c * ν * (t : ℝ)) *
                (ν * ‖u t‖ + ν ^ (5 / 3 : ℝ) * normH1 P (u t))) ∧
            IntegrableOn (fun t : ℝ =>
              (Real.exp (c * ν * t) * normH2 P (u t.toNNReal)) ^ 2) (Set.Ioi 0) ∧
            (⨆ t : ℝ≥0, Real.exp (c * ν * (t : ℝ)) *
                (ν * ‖u t‖ + ν ^ (5 / 3 : ℝ) * normH1 P (u t))) +
              ν ^ (13 / 6 : ℝ) * Real.sqrt
                (∫ t in Set.Ioi (0 : ℝ),
                  (Real.exp (c * ν * t) * normH2 P (u t.toNNReal)) ^ 2) ≤
              C * normH1 P u_in := by
  obtain ⟨c, C, νStar, hc, hC, hν, hLin⟩ := theorem_1_1_linear hCWZ hPDE hCh
  exact nonlinear_theorem_1_2_of_linear hPDE hNL c C νStar hc hC hν fun P ν hν0 hνle =>
    let ⟨S, _, hSem, _, hBound, _⟩ := hLin P ν hν0 hνle
    ⟨S, hSem, hBound⟩

end PipePeakGrowth
