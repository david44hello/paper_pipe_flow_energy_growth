-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
public import PipePeakGrowth.Proofs.ModalReduction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Section 8: Split Pressure Estimate (Lemma 8.1), `H¹/H²` Linear Bound (8.2), and Theorem 1.2

Proves:
- `lemma_8_1_stokespress`: eq. (8.1), `|Re ⟨V ∂_z v, A v⟩| ≤ C (‖∇v‖₂² + ‖∇v‖₂^{3/2} ‖A v‖₂^{1/2})`
  from disk Neumann duality + wall trace and our uniform Stokes `H²` bound (2.1).
- `young_four_four_thirds`: `x³ y ≤ (3/4) x⁴ + (1/4) y⁴` for `x, y ≥ 0`.
- `linear_H1_H2_bound`: eq. (8.2), `supH1 + √ν L2H2 ≤ C ν^{-5/3} Y` via Young (4, 4/3) and (2.3).
- `nonlinear_theorem_1_2_of_linear`: Banach contraction via geometric Picard iteration in the `𝒳`-norm
  with exact bilinear exponent `3/4 + 13/12 + 5/3 = 7/2` (`ν⁻⁴` after linear solve), proving
  Theorem 1.2 from Theorem 1.1's global linear semigroup bound.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ## 1. Lemma 8.1: Split Pressure Estimate (eq. (8.1)) -/

/-- **Lemma 8.1 (`stokespress`)**: Combining disk Neumann duality, axial mean wall trace,
    multiplicative trace, and uniform Stokes `H²` regularity (2.1) yields eq. (8.1) on the
    concrete transport-Stokes pairing `transportStokesPair P v Av`. -/
theorem lemma_8_1_stokespress {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) (hNL : NonlinearPDEInputs) :
    ∃ C_adv : ℝ, 0 < C_adv ∧
      ∀ (P : Pipe) (v Av : Velocity P), StokesGraph P v Av →
        transportStokesPair P v Av ≤ C_adv * (normGrad P v ^ 2 + normGrad P v ^ (3 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨C_S, hCS_pos, hStokes⟩ := uniform_stokes_H2 hPDE hNL
  let C_nt := hNL.C_neumann_trace
  have hCnt : 0 < C_nt := hNL.C_neumann_trace_pos
  let C_adv : ℝ := max C_nt (C_nt ^ 2 * C_S ^ (1 / 2 : ℝ))
  have hCadv_pos : 0 < C_adv := lt_of_lt_of_le hCnt (le_max_left _ _)
  refine ⟨C_adv, hCadv_pos, ?_⟩
  intro P v Av hS
  obtain ⟨wallTrace, hwt_nn, hwt_le, hadv_le⟩ := hNL.stokes_pressure_trace_bound P v Av hS
  have hH2 := hStokes P v Av hS
  have hG_nn : 0 ≤ normGrad P v := Real.sqrt_nonneg _
  have hH2_nn : 0 ≤ normH2 P v := Real.sqrt_nonneg _
  have hAv_nn : 0 ≤ ‖Av‖ := norm_nonneg _
  have hwt_bound : wallTrace ≤ C_nt * C_S ^ (1 / 2 : ℝ) * normGrad P v ^ (1 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ) := by
    have hpow : normH2 P v ^ (1 / 2 : ℝ) ≤ (C_S * ‖Av‖) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hH2_nn hH2 (by norm_num)
    rw [Real.mul_rpow hCS_pos.le hAv_nn] at hpow
    calc wallTrace ≤ C_nt * normGrad P v ^ (1 / 2 : ℝ) * normH2 P v ^ (1 / 2 : ℝ) := hwt_le
      _ ≤ C_nt * normGrad P v ^ (1 / 2 : ℝ) * (C_S ^ (1 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C_nt * C_S ^ (1 / 2 : ℝ) * normGrad P v ^ (1 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ) := by ring
  have hprod : normGrad P v * normGrad P v ^ (1 / 2 : ℝ) = normGrad P v ^ (3 / 2 : ℝ) := by
    by_cases hG0 : normGrad P v = 0
    · rw [hG0]; norm_num
    · have hG_pos : 0 < normGrad P v := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      conv_lhs => arg 1; rw [← Real.rpow_one (normGrad P v)]
      rw [← Real.rpow_add hG_pos]; norm_num
  calc transportStokesPair P v Av ≤ C_nt * (normGrad P v ^ 2 + normGrad P v * wallTrace) := hadv_le
    _ ≤ C_nt * (normGrad P v ^ 2 + normGrad P v * (C_nt * C_S ^ (1 / 2 : ℝ) * normGrad P v ^ (1 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwt_bound hG_nn)) hCnt.le
    _ = C_nt * normGrad P v ^ 2 + (C_nt ^ 2 * C_S ^ (1 / 2 : ℝ)) * (normGrad P v * normGrad P v ^ (1 / 2 : ℝ)) * ‖Av‖ ^ (1 / 2 : ℝ) := by ring
    _ = C_nt * normGrad P v ^ 2 + (C_nt ^ 2 * C_S ^ (1 / 2 : ℝ)) * (normGrad P v ^ (3 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ)) := by
        rw [hprod]; ring
    _ ≤ C_adv * normGrad P v ^ 2 + C_adv * (normGrad P v ^ (3 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = C_adv * (normGrad P v ^ 2 + normGrad P v ^ (3 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ)) := by ring

/-! ## 2. Young's Inequality (Exponents 4 and 4/3) and Eq. (8.2) -/

/-- Elementary Young inequality with exponents `4/3` and `4`: `x³ y ≤ (3/4) x⁴ + (1/4) y⁴`. -/
lemma young_four_four_thirds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 * y ≤ (3 / 4 : ℝ) * x ^ 4 + (1 / 4 : ℝ) * y ^ 4 := by
  have h : 0 ≤ (x - y) ^ 2 * (3 * x ^ 2 + 2 * x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Scaled absorption of `K * a^{3/2} * b^{1/2}` by `(1/4) ν b²` at cost `ν^{-1/3} a²`. -/
lemma young_advection_absorb {K ν a b : ℝ} (hK : 0 < K) (hν : 0 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    K * (a ^ (3 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ≤
      (3 / 4 : ℝ) * K ^ (4 / 3 : ℝ) * ν ^ (-(1 / 3 : ℝ)) * a ^ 2 + (1 / 4 : ℝ) * ν * b ^ 2 := by
  let x : ℝ := K ^ (1 / 3 : ℝ) * ν ^ (-(1 / 12 : ℝ)) * a ^ (1 / 2 : ℝ)
  let y : ℝ := ν ^ (1 / 4 : ℝ) * b ^ (1 / 2 : ℝ)
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hY := young_four_four_thirds hx hy
  have hLHS : x ^ 3 * y = K * (a ^ (3 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
    have hK3 : (K ^ (1 / 3 : ℝ)) ^ 3 = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
    have hν3 : (ν ^ (-(1 / 12 : ℝ))) ^ 3 * ν ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_add hν]; norm_num
    have ha3 : (a ^ (1 / 2 : ℝ)) ^ 3 = a ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    dsimp only [x, y]
    calc (K ^ (1 / 3 : ℝ) * ν ^ (-(1 / 12 : ℝ)) * a ^ (1 / 2 : ℝ)) ^ 3 * (ν ^ (1 / 4 : ℝ) * b ^ (1 / 2 : ℝ))
        = (K ^ (1 / 3 : ℝ)) ^ 3 * ((ν ^ (-(1 / 12 : ℝ))) ^ 3 * ν ^ (1 / 4 : ℝ)) *
          ((a ^ (1 / 2 : ℝ)) ^ 3 * b ^ (1 / 2 : ℝ)) := by ring
      _ = K * 1 * (a ^ (3 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by rw [hK3, hν3, ha3]
      _ = K * (a ^ (3 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by ring
  have hX4 : x ^ 4 = K ^ (4 / 3 : ℝ) * ν ^ (-(1 / 3 : ℝ)) * a ^ 2 := by
    have hK4 : (K ^ (1 / 3 : ℝ)) ^ 4 = K ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
    have hν4 : (ν ^ (-(1 / 12 : ℝ))) ^ 4 = ν ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
    have ha4 : (a ^ (1 / 2 : ℝ)) ^ 4 = a ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    dsimp only [x]
    calc (K ^ (1 / 3 : ℝ) * ν ^ (-(1 / 12 : ℝ)) * a ^ (1 / 2 : ℝ)) ^ 4
        = (K ^ (1 / 3 : ℝ)) ^ 4 * (ν ^ (-(1 / 12 : ℝ))) ^ 4 * (a ^ (1 / 2 : ℝ)) ^ 4 := by ring
      _ = K ^ (4 / 3 : ℝ) * ν ^ (-(1 / 3 : ℝ)) * a ^ 2 := by rw [hK4, hν4, ha4]
  have hY4 : y ^ 4 = ν * b ^ 2 := by
    have hν4 : (ν ^ (1 / 4 : ℝ)) ^ 4 = ν := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
    have hb4 : (b ^ (1 / 2 : ℝ)) ^ 4 = b ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
    dsimp only [y]
    calc (ν ^ (1 / 4 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 4
        = (ν ^ (1 / 4 : ℝ)) ^ 4 * (b ^ (1 / 2 : ℝ)) ^ 4 := by ring
      _ = ν * b ^ 2 := by rw [hν4, hb4]
  rw [hLHS, hX4, hY4] at hY
  linarith

/-- **Eq. (8.2)**: From `(2.3)` and the `A u` energy inequality with Lemma 8.1, derive
    `supH1 + √ν L2H2 ≤ C_H1 * ν^{-5/3} * Y` for `0 < ν ≤ 1`. -/
theorem linear_H1_H2_bound
    {ν C_L2 C_adv C_E uIn_H1 g_L2 supL2 L2H1 supH1 L2H2 L2W : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hCL2 : 0 < C_L2) (hCadv : 0 < C_adv) (hCE : 0 < C_E)
    (huIn_nn : 0 ≤ uIn_H1) (hg_nn : 0 ≤ g_L2)
    (hsupL2_nn : 0 ≤ supL2) (hL2H1_nn : 0 ≤ L2H1) (hsupH1_nn : 0 ≤ supH1)
    (hL2H2_nn : 0 ≤ L2H2) (hL2W_nn : 0 ≤ L2W)
    (h23 : supL2 + Real.sqrt ν * L2H1 + L2W ≤ C_L2 * ν⁻¹ * (uIn_H1 + ν ^ (-(1 / 2 : ℝ)) * g_L2))
    (hEn : supH1 ^ 2 + ν * L2H2 ^ 2 ≤
      C_E * (uIn_H1 ^ 2 +
        C_adv * (L2H1 ^ 2 + L2H1 ^ (3 / 2 : ℝ) * L2H2 ^ (1 / 2 : ℝ)) +
        (L2W + g_L2) * L2H2)) :
    let Y := uIn_H1 + ν ^ (-(1 / 2 : ℝ)) * g_L2
    let C_sq := 2 * (C_E + (C_E * C_adv + (3 / 4 : ℝ) * (C_E * C_adv) ^ (4 / 3 : ℝ)) * C_L2 ^ 2 +
      2 * C_E ^ 2 * (C_L2 ^ 2 + 1))
    supH1 + Real.sqrt ν * L2H2 ≤ 2 * Real.sqrt C_sq * ν ^ (-(5 / 3 : ℝ)) * Y := by
  intro Y C_sq
  have hY_nn : 0 ≤ Y := by positivity
  have hY_uIn : uIn_H1 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hY_g : ν ^ (-(1 / 2 : ℝ)) * g_L2 ≤ Y := le_add_of_nonneg_left huIn_nn
  -- Young absorption on `C_E * C_adv * L2H1^{3/2} * L2H2^{1/2}`
  have hY1 := young_advection_absorb (mul_pos hCE hCadv) hν hL2H1_nn hL2H2_nn
  -- Young absorption on `C_E * (L2W + g_L2) * L2H2 ≤ (1/4) ν L2H2² + C_E² ν⁻¹ (L2W + g_L2)²`
  have hY2 : C_E * (L2W + g_L2) * L2H2 ≤
      (1 / 4 : ℝ) * ν * L2H2 ^ 2 + C_E ^ 2 * ν⁻¹ * (L2W + g_L2) ^ 2 := by
    have hsq : 0 ≤ (C_E * (L2W + g_L2) / Real.sqrt ν - (1 / 2 : ℝ) * Real.sqrt ν * L2H2) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
    have hrt_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have hexp : (C_E * (L2W + g_L2) / Real.sqrt ν - (1 / 2 : ℝ) * Real.sqrt ν * L2H2) ^ 2 =
        C_E ^ 2 * ν⁻¹ * (L2W + g_L2) ^ 2 - C_E * (L2W + g_L2) * L2H2 + (1 / 4 : ℝ) * ν * L2H2 ^ 2 := by
      field_simp [hrt_pos.ne', hν.ne']
      rw [hrt]; ring
    linarith
  have hcomb : supH1 ^ 2 + (1 / 2 : ℝ) * ν * L2H2 ^ 2 ≤
      C_E * uIn_H1 ^ 2 +
      (C_E * C_adv + (3 / 4 : ℝ) * (C_E * C_adv) ^ (4 / 3 : ℝ) * ν ^ (-(1 / 3 : ℝ))) * L2H1 ^ 2 +
      C_E ^ 2 * ν⁻¹ * (L2W + g_L2) ^ 2 := by
    have hEn' : supH1 ^ 2 + ν * L2H2 ^ 2 ≤
        C_E * uIn_H1 ^ 2 + C_E * C_adv * L2H1 ^ 2 +
        (C_E * C_adv) * (L2H1 ^ (3 / 2 : ℝ) * L2H2 ^ (1 / 2 : ℝ)) +
        C_E * (L2W + g_L2) * L2H2 := by linarith
    linarith
  -- Bounds from (2.3)
  have hL2H1_le : L2H1 ≤ C_L2 * ν ^ (-(3 / 2 : ℝ)) * Y := by
    have h1 : Real.sqrt ν * L2H1 ≤ C_L2 * ν⁻¹ * Y := by linarith
    have hrt_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have hpow : ν⁻¹ / Real.sqrt ν = ν ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one ν, ← Real.rpow_neg hν.le,
          ← Real.rpow_add hν]; norm_num
    calc L2H1 = (Real.sqrt ν * L2H1) / Real.sqrt ν := by field_simp [hrt_pos.ne']
      _ ≤ (C_L2 * ν⁻¹ * Y) / Real.sqrt ν := div_le_div_of_nonneg_right h1 hrt_pos.le
      _ = C_L2 * (ν⁻¹ / Real.sqrt ν) * Y := by ring
      _ = C_L2 * ν ^ (-(3 / 2 : ℝ)) * Y := by rw [hpow]
  have hL2W_le : L2W ≤ C_L2 * ν⁻¹ * Y := by
    have : 0 ≤ Real.sqrt ν * L2H1 := by positivity
    linarith
  have hν_m13 : 1 ≤ ν ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hν.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hν _)).mpr (Real.rpow_le_one hν.le hν1 (by norm_num))
  have hν_m103 : 1 ≤ ν ^ (-(10 / 3 : ℝ)) := by
    rw [Real.rpow_neg hν.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hν _)).mpr (Real.rpow_le_one hν.le hν1 (by norm_num))
  have hν_m3_le : ν ^ (-3 : ℝ) ≤ ν ^ (-(10 / 3 : ℝ)) := by
    rw [Real.rpow_neg hν.le, Real.rpow_neg hν.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hν _)
      (Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num))
  have hL2H1_sq : L2H1 ^ 2 ≤ C_L2 ^ 2 * ν ^ (-3 : ℝ) * Y ^ 2 := by
    have hpow : (ν ^ (-(3 / 2 : ℝ))) ^ 2 = ν ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
    calc L2H1 ^ 2 ≤ (C_L2 * ν ^ (-(3 / 2 : ℝ)) * Y) ^ 2 := by nlinarith only [hL2H1_nn, hL2H1_le]
      _ = C_L2 ^ 2 * (ν ^ (-(3 / 2 : ℝ))) ^ 2 * Y ^ 2 := by ring
      _ = C_L2 ^ 2 * ν ^ (-3 : ℝ) * Y ^ 2 := by rw [hpow]
  have hν13_L2H1_sq : ν ^ (-(1 / 3 : ℝ)) * L2H1 ^ 2 ≤ C_L2 ^ 2 * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
    have hpow : ν ^ (-(1 / 3 : ℝ)) * ν ^ (-3 : ℝ) = ν ^ (-(10 / 3 : ℝ)) := by
      rw [← Real.rpow_add hν]; norm_num
    calc ν ^ (-(1 / 3 : ℝ)) * L2H1 ^ 2
        ≤ ν ^ (-(1 / 3 : ℝ)) * (C_L2 ^ 2 * ν ^ (-3 : ℝ) * Y ^ 2) :=
          mul_le_mul_of_nonneg_left hL2H1_sq (by positivity)
      _ = C_L2 ^ 2 * (ν ^ (-(1 / 3 : ℝ)) * ν ^ (-3 : ℝ)) * Y ^ 2 := by ring
      _ = C_L2 ^ 2 * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by rw [hpow]
  have hW_g_sq : ν⁻¹ * (L2W + g_L2) ^ 2 ≤ 2 * (C_L2 ^ 2 + 1) * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
    have h2sq : (L2W + g_L2) ^ 2 ≤ 2 * L2W ^ 2 + 2 * g_L2 ^ 2 := by nlinarith [sq_nonneg (L2W - g_L2)]
    have hW2 : ν⁻¹ * L2W ^ 2 ≤ C_L2 ^ 2 * ν ^ (-3 : ℝ) * Y ^ 2 := by
      have hpow : ν⁻¹ * (ν⁻¹) ^ 2 = ν ^ (-3 : ℝ) := by
        rw [← Real.rpow_neg_one ν, ← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_add hν]; norm_num
      have hL2W2 : L2W ^ 2 ≤ (C_L2 * ν⁻¹ * Y) ^ 2 := by nlinarith only [hL2W_nn, hL2W_le]
      calc ν⁻¹ * L2W ^ 2 ≤ ν⁻¹ * (C_L2 * ν⁻¹ * Y) ^ 2 := mul_le_mul_of_nonneg_left hL2W2 (by positivity)
        _ = C_L2 ^ 2 * (ν⁻¹ * (ν⁻¹) ^ 2) * Y ^ 2 := by ring
        _ = C_L2 ^ 2 * ν ^ (-3 : ℝ) * Y ^ 2 := by rw [hpow]
    have hg2 : ν⁻¹ * g_L2 ^ 2 ≤ Y ^ 2 := by
      have hpow : (ν ^ (-(1 / 2 : ℝ)) * g_L2) ^ 2 = ν⁻¹ * g_L2 ^ 2 := by
        rw [mul_pow]; congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num; rw [Real.rpow_neg_one]
      rw [← hpow]
      have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * g_L2 := by positivity
      nlinarith only [hnn, hY_g]
    have hW3 : C_L2 ^ 2 * ν ^ (-3 : ℝ) * Y ^ 2 ≤ C_L2 ^ 2 * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
      have : 0 ≤ C_L2 ^ 2 * Y ^ 2 := by positivity
      nlinarith only [hν_m3_le, this]
    have hg3 : Y ^ 2 ≤ ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by nlinarith only [hν_m103, sq_nonneg Y]
    have : ν⁻¹ * (L2W + g_L2) ^ 2 ≤ 2 * (ν⁻¹ * L2W ^ 2) + 2 * (ν⁻¹ * g_L2 ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left h2sq (inv_nonneg.mpr hν.le)
      linarith
    linarith
  have huIn_sq : uIn_H1 ^ 2 ≤ ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
    have h1 : uIn_H1 ^ 2 ≤ Y ^ 2 := by nlinarith only [huIn_nn, hY_uIn]
    nlinarith only [h1, hν_m103, sq_nonneg Y]
  have hmain_sq : supH1 ^ 2 + (Real.sqrt ν * L2H2) ^ 2 ≤ C_sq * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hν.le]
    have hterm_a : C_E * C_adv * L2H1 ^ 2 ≤ C_E * C_adv * C_L2 ^ 2 * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
      have h1 : L2H1 ^ 2 ≤ C_L2 ^ 2 * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
        have : 0 ≤ C_L2 ^ 2 * Y ^ 2 := by positivity
        nlinarith only [hL2H1_sq, hν_m3_le, this]
      have : 0 ≤ C_E * C_adv := by positivity
      nlinarith only [h1, this]
    have hterm_b : (3 / 4 : ℝ) * (C_E * C_adv) ^ (4 / 3 : ℝ) * ν ^ (-(1 / 3 : ℝ)) * L2H1 ^ 2 ≤
        (3 / 4 : ℝ) * (C_E * C_adv) ^ (4 / 3 : ℝ) * C_L2 ^ 2 * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
      have : 0 ≤ (3 / 4 : ℝ) * (C_E * C_adv) ^ (4 / 3 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hν13_L2H1_sq this
      linarith
    have hterm_c : C_E ^ 2 * (ν⁻¹ * (L2W + g_L2) ^ 2) ≤
        2 * C_E ^ 2 * (C_L2 ^ 2 + 1) * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hW_g_sq (sq_nonneg C_E)
      linarith
    have hterm_u : C_E * uIn_H1 ^ 2 ≤ C_E * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
      nlinarith only [huIn_sq, hCE]
    dsimp only [C_sq]
    linarith [hcomb, sq_nonneg supH1]
  have hCsq_nn : 0 ≤ C_sq := by positivity
  have hpow10 : (ν ^ (-(5 / 3 : ℝ))) ^ 2 = ν ^ (-(10 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  have hsq_fin : (supH1 + Real.sqrt ν * L2H2) ^ 2 ≤ (2 * Real.sqrt C_sq * ν ^ (-(5 / 3 : ℝ)) * Y) ^ 2 := by
    have h2 : (supH1 + Real.sqrt ν * L2H2) ^ 2 ≤ 2 * (supH1 ^ 2 + (Real.sqrt ν * L2H2) ^ 2) := by
      nlinarith only [sq_nonneg (supH1 - Real.sqrt ν * L2H2)]
    have hR : (2 * Real.sqrt C_sq * ν ^ (-(5 / 3 : ℝ)) * Y) ^ 2 =
        4 * C_sq * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCsq_nn, hpow10]; ring
    rw [hR]
    have hnn : 0 ≤ C_sq * ν ^ (-(10 / 3 : ℝ)) * Y ^ 2 := by positivity
    linarith
  have hlhs_nn : 0 ≤ supH1 + Real.sqrt ν * L2H2 := add_nonneg hsupH1_nn (by positivity)
  have hrhs_nn : 0 ≤ 2 * Real.sqrt C_sq * ν ^ (-(5 / 3 : ℝ)) * Y := by positivity
  nlinarith only [hsq_fin, hlhs_nn, hrhs_nn]

/-! ## 3. Weighted `𝒳`-Norm and Banach Contraction for Theorem 1.2 -/

/-- The weighted norm `‖u‖_𝒳 = ν supL2 + ν^{3/2} L2H1 + ν^{5/3} supH1 + ν^{13/6} L2H2`. -/
def xNorm {P : Pipe} (E : StrongSpace P) (ν : ℝ) (u : E.Carrier) : ℝ :=
  ν * E.supL2 u + ν ^ (3 / 2 : ℝ) * E.L2H1 u + ν ^ (5 / 3 : ℝ) * E.supH1 u + ν ^ (13 / 6 : ℝ) * E.L2H2 u

lemma xNorm_nonneg {P : Pipe} (E : StrongSpace P) {ν : ℝ} (hν : 0 < ν) (u : E.Carrier) :
    0 ≤ xNorm E ν u := by
  unfold xNorm
  have := E.supL2_nn u; have := E.L2H1_nn u; have := E.supH1_nn u; have := E.L2H2_nn u
  positivity

lemma xNorm_add_le {P : Pipe} (E : StrongSpace P) {ν : ℝ} (hν : 0 < ν) (u v : E.Carrier) :
    xNorm E ν (u + v) ≤ xNorm E ν u + xNorm E ν v := by
  unfold xNorm
  have h1 := mul_le_mul_of_nonneg_left (E.supL2_tri u v) hν.le
  have h2 := mul_le_mul_of_nonneg_left (E.L2H1_tri u v) (Real.rpow_nonneg hν.le (3 / 2 : ℝ))
  have h3 := mul_le_mul_of_nonneg_left (E.supH1_tri u v) (Real.rpow_nonneg hν.le (5 / 3 : ℝ))
  have h4 := mul_le_mul_of_nonneg_left (E.L2H2_tri u v) (Real.rpow_nonneg hν.le (13 / 6 : ℝ))
  linarith

lemma xNorm_neg {P : Pipe} (E : StrongSpace P) (ν : ℝ) (u : E.Carrier) :
    xNorm E ν (-u) = xNorm E ν u := by
  simp [xNorm, E.supL2_neg, E.L2H1_neg, E.supH1_neg, E.L2H2_neg]

lemma xNorm_sub_le {P : Pipe} (E : StrongSpace P) {ν : ℝ} (hν : 0 < ν) (u v : E.Carrier) :
    xNorm E ν (u - v) ≤ xNorm E ν u + xNorm E ν v := by
  rw [sub_eq_add_neg]
  exact le_trans (xNorm_add_le E hν u (-v)) (by rw [xNorm_neg])

lemma norm_le_xNorm_scaled {P : Pipe} (E : StrongSpace P) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (u : E.Carrier) :
    ν ^ (13 / 6 : ℝ) * ‖u‖ ≤ xNorm E ν u := by
  rw [E.norm_eq u]
  unfold xNorm
  have h1 : ν ^ (13 / 6 : ℝ) ≤ ν := by
    conv_rhs => rw [← Real.rpow_one ν]
    exact Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have h2 : ν ^ (13 / 6 : ℝ) ≤ ν ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have h3 : ν ^ (13 / 6 : ℝ) ≤ ν ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have hs1 := mul_le_mul_of_nonneg_right h1 (E.supL2_nn u)
  have hs2 := mul_le_mul_of_nonneg_right h2 (E.L2H1_nn u)
  have hs3 := mul_le_mul_of_nonneg_right h3 (E.supH1_nn u)
  linarith

lemma xNorm_le_norm {P : Pipe} (E : StrongSpace P) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (u : E.Carrier) :
    xNorm E ν u ≤ ‖u‖ := by
  rw [E.norm_eq u]
  unfold xNorm
  have h2 : ν ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hν.le hν1 (by norm_num)
  have h3 : ν ^ (5 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hν.le hν1 (by norm_num)
  have h4 : ν ^ (13 / 6 : ℝ) ≤ 1 := Real.rpow_le_one hν.le hν1 (by norm_num)
  have hs1 := mul_le_mul_of_nonneg_right hν1 (E.supL2_nn u)
  have hs2 := mul_le_mul_of_nonneg_right h2 (E.L2H1_nn u)
  have hs3 := mul_le_mul_of_nonneg_right h3 (E.supH1_nn u)
  have hs4 := mul_le_mul_of_nonneg_right h4 (E.L2H2_nn u)
  linarith

/-- **Bilinear forcing exponent (`3/4 + 13/12 + 5/3 = 7/2`)**:
    `g_L2(u, v) = C_ag * L2H1(u)^{1/2} * L2H2(u)^{1/2} * supH1(v) ≤ C_ag * ν^{-7/2} * xNorm u * xNorm v`. -/
lemma bilinear_forcing_bound {P : Pipe} (E : StrongSpace P) {ν C_ag : ℝ}
    (hν : 0 < ν) (hCag : 0 < C_ag) (u v : E.Carrier) :
    C_ag * E.L2H1 u ^ (1 / 2 : ℝ) * E.L2H2 u ^ (1 / 2 : ℝ) * E.supH1 v ≤
      C_ag * ν ^ (-(7 / 2 : ℝ)) * xNorm E ν u * xNorm E ν v := by
  have hxu : 0 ≤ xNorm E ν u := xNorm_nonneg E hν u
  have hxv : 0 ≤ xNorm E ν v := xNorm_nonneg E hν v
  have h1 : E.L2H1 u ≤ ν ^ (-(3 / 2 : ℝ)) * xNorm E ν u := by
    have hle : ν ^ (3 / 2 : ℝ) * E.L2H1 u ≤ xNorm E ν u := by
      unfold xNorm
      have := E.supL2_nn u; have := E.supH1_nn u; have := E.L2H2_nn u
      have hnn1 : 0 ≤ ν * E.supL2 u := by positivity
      have hnn3 : 0 ≤ ν ^ (5 / 3 : ℝ) * E.supH1 u := by positivity
      have hnn4 : 0 ≤ ν ^ (13 / 6 : ℝ) * E.L2H2 u := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hν.le (-(3 / 2 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hν] at hmul
    norm_num at hmul
    exact hmul
  have h2 : E.L2H2 u ≤ ν ^ (-(13 / 6 : ℝ)) * xNorm E ν u := by
    have hle : ν ^ (13 / 6 : ℝ) * E.L2H2 u ≤ xNorm E ν u := by
      unfold xNorm
      have := E.supL2_nn u; have := E.L2H1_nn u; have := E.supH1_nn u
      have hnn1 : 0 ≤ ν * E.supL2 u := by positivity
      have hnn2 : 0 ≤ ν ^ (3 / 2 : ℝ) * E.L2H1 u := by positivity
      have hnn3 : 0 ≤ ν ^ (5 / 3 : ℝ) * E.supH1 u := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hν.le (-(13 / 6 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hν] at hmul
    norm_num at hmul
    exact hmul
  have h3 : E.supH1 v ≤ ν ^ (-(5 / 3 : ℝ)) * xNorm E ν v := by
    have hle : ν ^ (5 / 3 : ℝ) * E.supH1 v ≤ xNorm E ν v := by
      unfold xNorm
      have := E.supL2_nn v; have := E.L2H1_nn v; have := E.L2H2_nn v
      have hnn1 : 0 ≤ ν * E.supL2 v := by positivity
      have hnn2 : 0 ≤ ν ^ (3 / 2 : ℝ) * E.L2H1 v := by positivity
      have hnn4 : 0 ≤ ν ^ (13 / 6 : ℝ) * E.L2H2 v := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hν.le (-(5 / 3 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hν] at hmul
    norm_num at hmul
    exact hmul
  have hr1 : E.L2H1 u ^ (1 / 2 : ℝ) ≤ ν ^ (-(3 / 4 : ℝ)) * xNorm E ν u ^ (1 / 2 : ℝ) := by
    calc E.L2H1 u ^ (1 / 2 : ℝ) ≤ (ν ^ (-(3 / 2 : ℝ)) * xNorm E ν u) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (E.L2H1_nn u) h1 (by norm_num)
      _ = (ν ^ (-(3 / 2 : ℝ))) ^ (1 / 2 : ℝ) * xNorm E ν u ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (Real.rpow_nonneg hν.le _) hxu
      _ = ν ^ (-(3 / 4 : ℝ)) * xNorm E ν u ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hν.le]; norm_num
  have hr2 : E.L2H2 u ^ (1 / 2 : ℝ) ≤ ν ^ (-(13 / 12 : ℝ)) * xNorm E ν u ^ (1 / 2 : ℝ) := by
    calc E.L2H2 u ^ (1 / 2 : ℝ) ≤ (ν ^ (-(13 / 6 : ℝ)) * xNorm E ν u) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (E.L2H2_nn u) h2 (by norm_num)
      _ = (ν ^ (-(13 / 6 : ℝ))) ^ (1 / 2 : ℝ) * xNorm E ν u ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (Real.rpow_nonneg hν.le _) hxu
      _ = ν ^ (-(13 / 12 : ℝ)) * xNorm E ν u ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hν.le]; norm_num
  have hprod_xu : xNorm E ν u ^ (1 / 2 : ℝ) * xNorm E ν u ^ (1 / 2 : ℝ) = xNorm E ν u := by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hxu]
  have hpow_tot : ν ^ (-(3 / 4 : ℝ)) * ν ^ (-(13 / 12 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) = ν ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν, ← Real.rpow_add hν]; norm_num
  calc C_ag * E.L2H1 u ^ (1 / 2 : ℝ) * E.L2H2 u ^ (1 / 2 : ℝ) * E.supH1 v
      ≤ C_ag * (ν ^ (-(3 / 4 : ℝ)) * xNorm E ν u ^ (1 / 2 : ℝ)) *
          (ν ^ (-(13 / 12 : ℝ)) * xNorm E ν u ^ (1 / 2 : ℝ)) * (ν ^ (-(5 / 3 : ℝ)) * xNorm E ν v) := by
        have hp1 := mul_le_mul_of_nonneg_left hr1 hCag.le
        have hp2 := mul_le_mul hp1 hr2 (Real.rpow_nonneg (E.L2H2_nn u) _) (by positivity)
        exact mul_le_mul hp2 h3 (E.supH1_nn v) (by positivity)
    _ = C_ag * (ν ^ (-(3 / 4 : ℝ)) * ν ^ (-(13 / 12 : ℝ)) * ν ^ (-(5 / 3 : ℝ))) *
          (xNorm E ν u ^ (1 / 2 : ℝ) * xNorm E ν u ^ (1 / 2 : ℝ)) * xNorm E ν v := by ring
    _ = C_ag * ν ^ (-(7 / 2 : ℝ)) * xNorm E ν u * xNorm E ν v := by rw [hpow_tot, hprod_xu]

/-- **Theorem 1.2 (Nonlinear Stability with Length-Independent `ε ν⁴` Radius)** derived from
    the uniform linear semigroup bound (Theorem 1.1) and Lemma 8.1 via Banach contraction. -/
theorem nonlinear_theorem_1_2_of_linear
    {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) (hNL : NonlinearPDEInputs)
    (c_lin C_lin_sem νStar_lin : ℝ)
    (hc_pos : 0 < c_lin) (hC_pos : 0 < C_lin_sem) (hνStar_pos : 0 < νStar_lin)
    (hSem : ∀ (P : Pipe) (ν : ℝ), 0 < ν → ν ≤ νStar_lin →
      ∃ S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P,
        IsSemigroup P ν S ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ C_lin_sem * ν⁻¹ * Real.exp (-(c_lin * ν * (t : ℝ)))) :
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
  obtain ⟨C_adv, hCadv_pos, hAdv⟩ := lemma_8_1_stokespress hPDE hNL
  obtain ⟨C_w, hCw_pos, hStrong⟩ := hNL.strong_evolution c_lin C_lin_sem C_adv hc_pos hC_pos hCadv_pos
  let C_E := hNL.C_energy_H1
  let C_ag := hNL.C_agmon_slab
  have hCE_pos : 0 < C_E := hNL.C_energy_H1_pos
  have hCag_pos : 0 < C_ag := hNL.C_agmon_slab_pos
  let C_sq : ℝ := 2 * (C_E + (C_E * C_adv + (3 / 4 : ℝ) * (C_E * C_adv) ^ (4 / 3 : ℝ)) * C_w ^ 2 +
    2 * C_E ^ 2 * (C_w ^ 2 + 1))
  have hCsq_pos : 0 < C_sq := by positivity
  let C_H1 : ℝ := 2 * Real.sqrt C_sq
  have hCH1_pos : 0 < C_H1 := by positivity
  let C_X : ℝ := C_w + C_H1
  have hCX_pos : 0 < C_X := by positivity
  let C_B : ℝ := C_X * C_ag
  have hCB_pos : 0 < C_B := mul_pos hCX_pos hCag_pos
  let ε : ℝ := 1 / (8 * C_X * C_B)
  have hε_pos : 0 < ε := by positivity
  let νStar : ℝ := min νStar_lin 1
  have hνStar_pos' : 0 < νStar := lt_min hνStar_pos zero_lt_one
  refine ⟨ε, c_lin / 2, 2 * C_X, νStar, hε_pos, by positivity, by positivity, hνStar_pos', ?_⟩
  intro P ν hν hν_le u_in hSol hReal hH10 hSmall
  have hν_lin : ν ≤ νStar_lin := le_trans hν_le (min_le_left _ _)
  have hν1 : ν ≤ 1 := le_trans hν_le (min_le_right _ _)
  have hSemP := hSem P ν hν hν_lin
  obtain ⟨E, u_lin, B, hlin23, hlinEn, hB_addL, hB_addR, hB_est, hFix⟩ :=
    hStrong P ν hν hν1 hSemP (hAdv P) u_in hSol hReal hH10
  have huIn_L2_le_H1 : ‖u_in‖ ≤ normH1 P u_in := by
    rw [normH1]
    have hnn : 0 ≤ ∑ i : Fin 3, ‖weakD1 P u_in i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖u_in‖ = Real.sqrt (‖u_in‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖u_in‖ ^ 2 + ∑ i : Fin 3, ‖weakD1 P u_in i‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hH1_nn : 0 ≤ normH1 P u_in := Real.sqrt_nonneg _
  -- Step 1: Linear bound `xNorm E ν u_lin ≤ C_X * normH1 P u_in`
  have hlin_xNorm : xNorm E ν u_lin ≤ C_X * normH1 P u_in := by
    have h23' : E.supL2 u_lin + Real.sqrt ν * E.L2H1 u_lin + E.L2W u_lin ≤
        C_w * ν⁻¹ * (normH1 P u_in + ν ^ (-(1 / 2 : ℝ)) * 0) := by
      rw [mul_zero, add_zero]
      exact le_trans hlin23 (mul_le_mul_of_nonneg_left huIn_L2_le_H1 (by positivity))
    have hEn' : E.supH1 u_lin ^ 2 + ν * E.L2H2 u_lin ^ 2 ≤
        C_E * (normH1 P u_in ^ 2 +
          C_adv * (E.L2H1 u_lin ^ 2 + E.L2H1 u_lin ^ (3 / 2 : ℝ) * E.L2H2 u_lin ^ (1 / 2 : ℝ)) +
          (E.L2W u_lin + 0) * E.L2H2 u_lin) := by
      simpa only [add_zero] using hlinEn
    have h82 := linear_H1_H2_bound hν hν1 hCw_pos hCadv_pos hCE_pos hH1_nn le_rfl
      (E.supL2_nn u_lin) (E.L2H1_nn u_lin) (E.supH1_nn u_lin) (E.L2H2_nn u_lin) (E.L2W_nn u_lin)
      h23' hEn'
    rw [mul_zero, add_zero] at h82 h23'
    have hpow1 : ν * Real.sqrt ν = ν ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one ν]
      rw [← Real.rpow_add hν]; norm_num
    have hpow2 : ν ^ (5 / 3 : ℝ) * Real.sqrt ν = ν ^ (13 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hν]; norm_num
    have hp1 : ν * E.supL2 u_lin + ν ^ (3 / 2 : ℝ) * E.L2H1 u_lin ≤ C_w * normH1 P u_in := by
      have h1 : E.supL2 u_lin + Real.sqrt ν * E.L2H1 u_lin ≤ C_w * ν⁻¹ * normH1 P u_in := by
        linarith [E.L2W_nn u_lin]
      have h2 := mul_le_mul_of_nonneg_left h1 hν.le
      calc ν * E.supL2 u_lin + ν ^ (3 / 2 : ℝ) * E.L2H1 u_lin
          = ν * (E.supL2 u_lin + Real.sqrt ν * E.L2H1 u_lin) := by rw [← hpow1]; ring
        _ ≤ ν * (C_w * ν⁻¹ * normH1 P u_in) := h2
        _ = C_w * normH1 P u_in := by field_simp [hν.ne']
    have hp2 : ν ^ (5 / 3 : ℝ) * E.supH1 u_lin + ν ^ (13 / 6 : ℝ) * E.L2H2 u_lin ≤ C_H1 * normH1 P u_in := by
      have h2 := mul_le_mul_of_nonneg_left h82 (Real.rpow_nonneg hν.le (5 / 3 : ℝ))
      have hcancel : ν ^ (5 / 3 : ℝ) * ν ^ (-(5 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hν]; norm_num
      calc ν ^ (5 / 3 : ℝ) * E.supH1 u_lin + ν ^ (13 / 6 : ℝ) * E.L2H2 u_lin
          = ν ^ (5 / 3 : ℝ) * (E.supH1 u_lin + Real.sqrt ν * E.L2H2 u_lin) := by rw [← hpow2]; ring
        _ ≤ ν ^ (5 / 3 : ℝ) * (C_H1 * ν ^ (-(5 / 3 : ℝ)) * normH1 P u_in) := h2
        _ = C_H1 * (ν ^ (5 / 3 : ℝ) * ν ^ (-(5 / 3 : ℝ))) * normH1 P u_in := by ring
        _ = C_H1 * normH1 P u_in := by rw [hcancel, mul_one]
    unfold xNorm; dsimp only [C_X]; linarith
  -- Step 2: Bilinear bound `xNorm E ν (B u v) ≤ C_B * ν^{-4} * xNorm u * xNorm v`
  have hB_xNorm : ∀ u v : E.Carrier,
      xNorm E ν (B u v) ≤ C_B * ν ^ (-4 : ℝ) * xNorm E ν u * xNorm E ν v := by
    intro u v
    obtain ⟨hB23, hBEn⟩ := hB_est u v
    set g_L2 := C_ag * E.L2H1 u ^ (1 / 2 : ℝ) * E.L2H2 u ^ (1 / 2 : ℝ) * E.supH1 v
    have hg_nn : 0 ≤ g_L2 := by
      have := E.L2H1_nn u; have := E.L2H2_nn u; have := E.supH1_nn v; positivity
    have h23' : E.supL2 (B u v) + Real.sqrt ν * E.L2H1 (B u v) + E.L2W (B u v) ≤
        C_w * ν⁻¹ * (0 + ν ^ (-(1 / 2 : ℝ)) * g_L2) := by
      simpa only [zero_add] using hB23
    have hEn' : E.supH1 (B u v) ^ 2 + ν * E.L2H2 (B u v) ^ 2 ≤
        C_E * (0 ^ 2 +
          C_adv * (E.L2H1 (B u v) ^ 2 + E.L2H1 (B u v) ^ (3 / 2 : ℝ) * E.L2H2 (B u v) ^ (1 / 2 : ℝ)) +
          (E.L2W (B u v) + g_L2) * E.L2H2 (B u v)) := by
      simpa only [sq, zero_mul, zero_add] using hBEn
    have h82 := linear_H1_H2_bound hν hν1 hCw_pos hCadv_pos hCE_pos le_rfl hg_nn
      (E.supL2_nn _) (E.L2H1_nn _) (E.supH1_nn _) (E.L2H2_nn _) (E.L2W_nn _) h23' hEn'
    rw [zero_add] at h82 h23'
    have hpow1 : ν * Real.sqrt ν = ν ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one ν]
      rw [← Real.rpow_add hν]; norm_num
    have hpow2 : ν ^ (5 / 3 : ℝ) * Real.sqrt ν = ν ^ (13 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hν]; norm_num
    have hp1 : ν * E.supL2 (B u v) + ν ^ (3 / 2 : ℝ) * E.L2H1 (B u v) ≤
        C_w * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by
      have h1 : E.supL2 (B u v) + Real.sqrt ν * E.L2H1 (B u v) ≤
          C_w * ν⁻¹ * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by linarith [E.L2W_nn (B u v)]
      have h2 := mul_le_mul_of_nonneg_left h1 hν.le
      calc ν * E.supL2 (B u v) + ν ^ (3 / 2 : ℝ) * E.L2H1 (B u v)
          = ν * (E.supL2 (B u v) + Real.sqrt ν * E.L2H1 (B u v)) := by rw [← hpow1]; ring
        _ ≤ ν * (C_w * ν⁻¹ * (ν ^ (-(1 / 2 : ℝ)) * g_L2)) := h2
        _ = C_w * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by field_simp [hν.ne']
    have hp2 : ν ^ (5 / 3 : ℝ) * E.supH1 (B u v) + ν ^ (13 / 6 : ℝ) * E.L2H2 (B u v) ≤
        C_H1 * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by
      have h2 := mul_le_mul_of_nonneg_left h82 (Real.rpow_nonneg hν.le (5 / 3 : ℝ))
      have hcancel : ν ^ (5 / 3 : ℝ) * ν ^ (-(5 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hν]; norm_num
      calc ν ^ (5 / 3 : ℝ) * E.supH1 (B u v) + ν ^ (13 / 6 : ℝ) * E.L2H2 (B u v)
          = ν ^ (5 / 3 : ℝ) * (E.supH1 (B u v) + Real.sqrt ν * E.L2H2 (B u v)) := by rw [← hpow2]; ring
        _ ≤ ν ^ (5 / 3 : ℝ) * (C_H1 * ν ^ (-(5 / 3 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * g_L2)) := h2
        _ = C_H1 * (ν ^ (5 / 3 : ℝ) * ν ^ (-(5 / 3 : ℝ))) * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by ring
        _ = C_H1 * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by rw [hcancel, mul_one]
    have hg_bound := bilinear_forcing_bound E hν hCag_pos u v
    have hpow4 : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(7 / 2 : ℝ)) = ν ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hν]; norm_num
    have htot : xNorm E ν (B u v) ≤ C_X * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := by
      unfold xNorm; dsimp only [C_X]; linarith
    calc xNorm E ν (B u v) ≤ C_X * (ν ^ (-(1 / 2 : ℝ)) * g_L2) := htot
      _ ≤ C_X * (ν ^ (-(1 / 2 : ℝ)) * (C_ag * ν ^ (-(7 / 2 : ℝ)) * xNorm E ν u * xNorm E ν v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_bound (Real.rpow_nonneg hν.le _)) hCX_pos.le
      _ = (C_X * C_ag) * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(7 / 2 : ℝ))) * xNorm E ν u * xNorm E ν v := by ring
      _ = C_B * ν ^ (-4 : ℝ) * xNorm E ν u * xNorm E ν v := by rw [hpow4]
  -- Step 3: Bilinear difference identity `B u u - B v v = B (u - v) u + B v (u - v)`
  have hB_sub : ∀ u v : E.Carrier, B u u - B v v = B (u - v) u + B v (u - v) := by
    intro u v
    have h1 : B (u - v) u + B v u = B u u := by
      rw [← hB_addL, sub_add_cancel]
    have h2 : B v (u - v) + B v v = B v u := by
      rw [← hB_addR, sub_add_cancel]
    have h3 : B (u - v) u + B v (u - v) + B v v = B u u := by
      rw [add_assoc, h2, h1]
    exact (eq_sub_of_add_eq h3).symm
  -- Step 4: Picard contraction on the ball `R₀ = 2 * C_X * normH1 P u_in`
  let R0 : ℝ := 2 * C_X * normH1 P u_in
  have hR0_nn : 0 ≤ R0 := by positivity
  have hContr_coeff : 2 * C_B * ν ^ (-4 : ℝ) * R0 ≤ 1 / 2 := by
    have hν4 : ν ^ (-4 : ℝ) * ν ^ (4 : ℕ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hν]; norm_num
    have hmul : C_B * ν ^ (-4 : ℝ) * R0 ≤ C_B * ν ^ (-4 : ℝ) * (2 * C_X * (ε * ν ^ (4 : ℕ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSmall (by positivity)) (by positivity)
    have hcalc : C_B * ν ^ (-4 : ℝ) * (2 * C_X * (ε * ν ^ (4 : ℕ))) = 1 / 4 := by
      dsimp only [ε]
      calc C_B * ν ^ (-4 : ℝ) * (2 * C_X * (1 / (8 * C_X * C_B) * ν ^ (4 : ℕ)))
          = (2 * C_X * C_B / (8 * C_X * C_B)) * (ν ^ (-4 : ℝ) * ν ^ (4 : ℕ)) := by ring
        _ = (1 / 4 : ℝ) * 1 := by
            rw [hν4]; field_simp [hCX_pos.ne', hCB_pos.ne']; ring
        _ = 1 / 4 := mul_one _
    linarith
  let Φ : E.Carrier → E.Carrier := fun u => u_lin + B u u
  have hΦ_ball : ∀ u : E.Carrier, xNorm E ν u ≤ R0 → xNorm E ν (Φ u) ≤ R0 := by
    intro u hu
    have h1 := xNorm_add_le E hν u_lin (B u u)
    have h2 := hB_xNorm u u
    have hu_nn := xNorm_nonneg E hν u
    have h3 : C_B * ν ^ (-4 : ℝ) * xNorm E ν u * xNorm E ν u ≤ (1 / 4 : ℝ) * R0 := by
      calc C_B * ν ^ (-4 : ℝ) * xNorm E ν u * xNorm E ν u
          ≤ C_B * ν ^ (-4 : ℝ) * R0 * R0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hu hu_nn (by positivity)
        _ ≤ (1 / 4 : ℝ) * R0 := by nlinarith only [hContr_coeff, hR0_nn]
    dsimp only [Φ, R0] at *
    linarith
  have hΦ_lip : ∀ u v : E.Carrier, xNorm E ν u ≤ R0 → xNorm E ν v ≤ R0 →
      xNorm E ν (Φ u - Φ v) ≤ (1 / 2 : ℝ) * xNorm E ν (u - v) := by
    intro u v hu hv
    have heq : Φ u - Φ v = B (u - v) u + B v (u - v) := by
      dsimp only [Φ]; rw [add_sub_add_left_eq_sub, hB_sub]
    rw [heq]
    have h1 := xNorm_add_le E hν (B (u - v) u) (B v (u - v))
    have h2 := hB_xNorm (u - v) u
    have h3 := hB_xNorm v (u - v)
    have hd_nn := xNorm_nonneg E hν (u - v)
    have hc_nn : 0 ≤ C_B * ν ^ (-4 : ℝ) := by positivity
    calc xNorm E ν (B (u - v) u + B v (u - v))
        ≤ C_B * ν ^ (-4 : ℝ) * xNorm E ν (u - v) * xNorm E ν u +
          C_B * ν ^ (-4 : ℝ) * xNorm E ν v * xNorm E ν (u - v) := by linarith
      _ = C_B * ν ^ (-4 : ℝ) * (xNorm E ν u + xNorm E ν v) * xNorm E ν (u - v) := by ring
      _ ≤ (2 * C_B * ν ^ (-4 : ℝ) * R0) * xNorm E ν (u - v) := by
          refine mul_le_mul_of_nonneg_right ?_ hd_nn
          nlinarith only [hu, hv, hc_nn]
      _ ≤ (1 / 2 : ℝ) * xNorm E ν (u - v) := mul_le_mul_of_nonneg_right hContr_coeff hd_nn
  -- Picard sequence `x_0 = 0`, `x_{k+1} = Φ x_k`
  let seq : ℕ → E.Carrier := fun k => Φ^[k] 0
  have hseq_ball : ∀ k : ℕ, xNorm E ν (seq k) ≤ R0 := by
    intro k
    induction k with
    | zero =>
      have h0 : xNorm E ν (0 : E.Carrier) = 0 := by
        have hle := xNorm_le_norm E hν hν1 (0 : E.Carrier)
        rw [norm_zero] at hle
        exact le_antisymm hle (xNorm_nonneg E hν 0)
      simpa [seq, h0] using hR0_nn
    | succ k ih =>
      simpa [seq, Function.iterate_succ_apply'] using hΦ_ball (seq k) ih
  have hseq_step : ∀ k : ℕ, xNorm E ν (seq (k + 1) - seq k) ≤ (1 / 2 : ℝ) ^ k * R0 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, seq, Function.iterate_zero_apply, sub_zero]
      exact hseq_ball 1
    | succ k ih =>
      have h1 : seq (k + 2) - seq (k + 1) = Φ (seq (k + 1)) - Φ (seq k) := by
        simp only [seq, Function.iterate_succ_apply']
      rw [h1]
      calc xNorm E ν (Φ (seq (k + 1)) - Φ (seq k))
          ≤ (1 / 2 : ℝ) * xNorm E ν (seq (k + 1) - seq k) :=
            hΦ_lip (seq (k + 1)) (seq k) (hseq_ball (k + 1)) (hseq_ball k)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * R0) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * R0 := by ring
  have hCauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (ν ^ (-(13 / 6 : ℝ)) * R0) (by norm_num) ?_
    intro k
    rw [dist_eq_norm, norm_sub_rev]
    have hsc := norm_le_xNorm_scaled E hν hν1 (seq (k + 1) - seq k)
    have hpos : 0 < ν ^ (13 / 6 : ℝ) := Real.rpow_pos_of_pos hν _
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsc (hseq_step k)) (Real.rpow_nonneg hν.le (-(13 / 6 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hν] at hmul
    norm_num at hmul
    linarith
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hxStar_ball : xNorm E ν xStar ≤ R0 := by
    refine le_of_tendsto (x := atTop) (f := fun k => xNorm E ν (seq k)) ?_ (Eventually.of_forall hseq_ball)
    -- `xNorm` is 1-Lipschitz wrt `‖·‖`!
    have hcont : Continuous (xNorm E ν) := by
      refine continuous_iff_continuousAt.mpr fun a => Metric.continuousAt_iff.mpr fun δ hδ => ?_
      refine ⟨δ, hδ, fun y hy => ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : xNorm E ν y - xNorm E ν a ≤ ‖y - a‖ := by
        have ht := xNorm_add_le E hν (y - a) a
        rw [sub_add_cancel] at ht
        linarith [xNorm_le_norm E hν hν1 (y - a)]
      have h2 : xNorm E ν a - xNorm E ν y ≤ ‖a - y‖ := by
        have ht := xNorm_add_le E hν (a - y) y
        rw [sub_add_cancel] at ht
        linarith [xNorm_le_norm E hν hν1 (a - y)]
      rw [dist_eq_norm] at hy
      rw [norm_sub_rev] at h2
      constructor <;> linarith
    exact hcont.continuousAt.tendsto.comp hxStar_lim
  have hxStar_fix : xStar = Φ xStar := by
    have hlim_succ : Tendsto (fun k => seq (k + 1)) atTop (𝓝 xStar) :=
      hxStar_lim.comp (tendsto_add_atTop_nat 1)
    have hlim_Φ : Tendsto (fun k => Φ (seq k)) atTop (𝓝 (Φ xStar)) := by
      rw [Metric.tendsto_atTop] at hxStar_lim ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := hxStar_lim (δ * ν ^ (13 / 6 : ℝ)) (mul_pos hδ (Real.rpow_pos_of_pos hν _))
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_le_xNorm_scaled E hν hν1 (Φ (seq k) - Φ xStar)
      have h2 := hΦ_lip (seq k) xStar (hseq_ball k) hxStar_ball
      have h3 := xNorm_le_norm E hν hν1 (seq k - xStar)
      have h4 := hN k hk
      rw [dist_eq_norm] at h4
      have hpos : 0 < ν ^ (13 / 6 : ℝ) := Real.rpow_pos_of_pos hν _
      have h5 : ν ^ (13 / 6 : ℝ) * ‖Φ (seq k) - Φ xStar‖ < ν ^ (13 / 6 : ℝ) * δ := by
        have : (1 / 2 : ℝ) * ‖seq k - xStar‖ ≤ ‖seq k - xStar‖ := by linarith [norm_nonneg (seq k - xStar)]
        nlinarith only [h1, h2, h3, h4, this, hpos]
      exact lt_of_mul_lt_mul_left h5 hpos.le
    have heq_seq : (fun k => seq (k + 1)) = (fun k => Φ (seq k)) := by
      ext k; simp [seq, Function.iterate_succ_apply']
    rw [heq_seq] at hlim_succ
    exact tendsto_nhds_unique hlim_succ hlim_Φ
  -- Step 5: Undo weight & conclude Theorem 1.2!
  obtain ⟨hSol_ns, hUniq⟩ := hFix xStar hxStar_fix
  obtain ⟨hBdd, hInt, hSup_le, hH2_le⟩ := E.eval_bounds xStar (c_lin / 2) ν (by positivity) hν
  refine ⟨fun t => (Real.exp (-((c_lin / 2) * ν * (t : ℝ))) : ℂ) • E.eval xStar t,
    hSol_ns, hUniq, hBdd, hInt, ?_⟩
  have hfin : (ν * E.supL2 xStar + ν ^ (5 / 3 : ℝ) * E.supH1 xStar) +
      ν ^ (13 / 6 : ℝ) * E.L2H2 xStar ≤ xNorm E ν xStar := by
    unfold xNorm
    have : 0 ≤ ν ^ (3 / 2 : ℝ) * E.L2H1 xStar := mul_nonneg (Real.rpow_nonneg hν.le _) (E.L2H1_nn xStar)
    linarith
  have hmul_H2 := mul_le_mul_of_nonneg_left hH2_le (Real.rpow_nonneg hν.le (13 / 6 : ℝ))
  dsimp only [R0] at hxStar_ball
  linarith

end PipePeakGrowth
