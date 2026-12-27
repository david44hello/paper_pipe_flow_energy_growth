-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Nonzero Angular Orders (`n ≥ 1`) and the Common Wall Profile

Proves:
- `lemma_4_1_err`: Lemma 4.1 (`|β| S_e ≲ S`, so `normArt + β * normErr ≲ S / (ν Z_*)`).
- `hardy_half_one`: 1D Hardy inequality on `(1/2, 1)` for smooth `w` with `w 1 = 0`.
- `exp_weight_integral`: integrating (4.3) against `2(1 - ρ) dρ` gives `‖(1 - r) U_a‖₂ ≲ A^{-3/2}`.
- `lemma_4_2_walldecay`: Lemma 4.2 (`m ‖W_a‖₂ + ‖W_a'‖₂ ≲ A^{-3/2}` and
  `‖a W_a'‖₂ ≲ min(1, ℓ²/n²) A^{-3/2}` via coercivity of `-𝒟`, 1D Hardy, and a `C²` cutoff).
- `nonaxisym_short_wave_multiplier`: cancellation `U_a - U_a = 0` in (3.4) and the `q^{-7/24}`
  estimate yielding eq. (3.2) for all `n ≥ 1` in the short-wave box.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set Filter ComplexConjugate
open scoped ContDiff Topology

private lemma contOn_intOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (h : ContinuousOn f (Set.Icc a b)) :
    IntegrableOn f (Set.Ioo a b) :=
  h.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma cont_intOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (h : Continuous f) :
    IntegrableOn f (Set.Ioo a b) :=
  h.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integrableOn_Ioo_iff_integrableOn_Ioc {f : ℝ → ℝ} {a b : ℝ} :
    IntegrableOn f (Set.Ioo a b) ↔ IntegrableOn f (Set.Ioc a b) :=
  integrableOn_congr_set_ae Ioo_ae_eq_Ioc

private lemma hasDerivAt_one_sub (r : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
  convert h using 1
  · ext t; rfl
  · ring

/-! ## 1. Lemma 4.1: Combined Artificial Part (`|β| S_e ≲ S`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 4.1 (`err`)**: Under `n ≥ 1`, `q = l / ν ≥ 1`, `l³ ≤ 9 q`, `m = n + l`,
    `Z_* = (n q)^{1/2} + (q² ‖λ‖)^{1/3}`, `A = (q ‖λ - 1‖)^{1/2} + q^{1/3} + m`,
    we have `β * S_e ≤ 10 * C_cwz² * S_val`, and hence
    `normArt + β * normErr ≤ (C_cwz + 10 * C_cwz³) * S_val / (ν * Z_*)`. -/
theorem lemma_4_1_err
    {C_cwz ν l S_val beta Se normArt normErr : ℝ} {n : ℕ} {lam : ℂ}
    (hC : 0 < C_cwz) (hn : 1 ≤ n) (hν : 0 < ν) (hl : 0 < l)
    (hq1 : 1 ≤ l / ν) (hl3 : l ^ 3 ≤ 9 * (l / ν)) (hS : 0 ≤ S_val)
    (hbeta_nn : 0 ≤ beta) (hSe_nn : 0 ≤ Se) (_hArt_nn : 0 ≤ normArt) (_hErr_nn : 0 ≤ normErr)
    (hArt : normArt ≤ C_cwz * S_val / (ν * (((n : ℝ) * (l / ν)) ^ (1 / 2 : ℝ) + ((l / ν) ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ))))
    (hBeta : beta ≤ C_cwz * (((l / ν) * ‖lam - 1‖) ^ (1 / 2 : ℝ) + (l / ν) ^ (1 / 3 : ℝ) + ((n : ℝ) + l)) *
      ((n : ℝ) + l) ^ (5 / 4 : ℝ) * S_val /
      (ν * (n : ℝ) * (l / ν) ^ (1 / 4 : ℝ) *
        (((n : ℝ) * (l / ν)) ^ (1 / 2 : ℝ) + ((l / ν) ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ)))
    (hSe : Se ≤ C_cwz * (ν * l ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) + l) ^ (-4 : ℝ) *
        (((l / ν) * ‖lam - 1‖) ^ (1 / 2 : ℝ) + (l / ν) ^ (1 / 3 : ℝ) + ((n : ℝ) + l)) ^ (-(1 / 2 : ℝ)) +
      (n : ℝ) ^ 2 * l * ((n : ℝ) + l) ^ (-(5 / 2 : ℝ)) *
        (((l / ν) * ‖lam - 1‖) ^ (1 / 2 : ℝ) + (l / ν) ^ (1 / 3 : ℝ) + ((n : ℝ) + l)) ^ (-2 : ℝ)))
    (hErr : normErr ≤ C_cwz * Se / (ν * (((n : ℝ) * (l / ν)) ^ (1 / 2 : ℝ) + ((l / ν) ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)))) :
    beta * Se ≤ 10 * C_cwz ^ 2 * S_val ∧
    normArt + beta * normErr ≤ (C_cwz + 10 * C_cwz ^ 3) * S_val /
      (ν * (((n : ℝ) * (l / ν)) ^ (1 / 2 : ℝ) + ((l / ν) ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ))) := by
  set q := l / ν
  set m := (n : ℝ) + l
  set Zstar := ((n : ℝ) * q) ^ (1 / 2 : ℝ) + (q ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)
  set A := (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) + q ^ (1 / 3 : ℝ) + m
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hm_ge_n : (n : ℝ) ≤ m := by dsimp only [m]; linarith
  have hm_ge_l : l ≤ m := by dsimp only [m]; linarith
  have hm_ge1 : 1 ≤ m := le_trans hn1 hm_ge_n
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
  have hZ_ge_nq : ((n : ℝ) * q) ^ (1 / 2 : ℝ) ≤ Zstar :=
    le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  have hZ_ge_q : q ^ (1 / 2 : ℝ) ≤ Zstar := by
    have h1 : q ^ (1 / 2 : ℝ) ≤ ((n : ℝ) * q) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hq_pos.le (by nlinarith) (by norm_num)
    exact le_trans h1 hZ_ge_nq
  have hZ_ge_lam : (q ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ) ≤ Zstar :=
    le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
  have hZ_pos : 0 < Zstar := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hZ_ge_q
  have hA_ge_q13 : q ^ (1 / 3 : ℝ) ≤ A := by
    dsimp only [A]
    have h1 : 0 ≤ (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    linarith
  have hA_ge_lam : (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) ≤ A := by
    dsimp only [A]
    have h1 : 0 ≤ q ^ (1 / 3 : ℝ) := Real.rpow_nonneg hq_pos.le _
    linarith
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hA_ge_q13
  -- Helper: `l^{1/4} ≤ 2 * q^{1/12}` and `l^{3/4} ≤ 2 * q^{1/4}` from `l³ ≤ 9 q`
  have hl_14 : l ^ (1 / 4 : ℝ) ≤ 2 * q ^ (1 / 12 : ℝ) := by
    have h1 : l ^ (3 : ℝ) ≤ 9 * q := by simpa [Real.rpow_ofNat] using hl3
    have h2 : l ^ (1 / 4 : ℝ) = (l ^ (3 : ℝ)) ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_mul hl.le]; norm_num
    have h9 : (9 : ℝ) ^ (1 / 12 : ℝ) ≤ 2 := by
      have hle : (9 : ℝ) ^ (1 / 12 : ℝ) ≤ (9 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h94 : ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (9 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hx2 : ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ 4 := by
        have hsq : (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = 9 := by
          linarith [show (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) by ring]
        nlinarith [sq_nonneg (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2)]
      have hlt2 : (9 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by nlinarith [sq_nonneg ((9 : ℝ) ^ (1 / 4 : ℝ))]
      linarith
    rw [h2]
    calc (l ^ (3 : ℝ)) ^ (1 / 12 : ℝ) ≤ (9 * q) ^ (1 / 12 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (9 : ℝ) ^ (1 / 12 : ℝ) * q ^ (1 / 12 : ℝ) := Real.mul_rpow (by norm_num) hq_pos.le
      _ ≤ 2 * q ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h9 (by positivity)
  have hl_34 : l ^ (3 / 4 : ℝ) ≤ 2 * q ^ (1 / 4 : ℝ) := by
    have h1 : l ^ (3 : ℝ) ≤ 9 * q := by simpa [Real.rpow_ofNat] using hl3
    have h2 : l ^ (3 / 4 : ℝ) = (l ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hl.le]; norm_num
    have h9 : (9 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h94 : ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (9 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hx2 : ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ 4 := by
        have hsq : (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = 9 := by
          linarith [show (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) by ring]
        nlinarith [sq_nonneg (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2)]
      nlinarith [sq_nonneg ((9 : ℝ) ^ (1 / 4 : ℝ))]
    rw [h2]
    calc (l ^ (3 : ℝ)) ^ (1 / 4 : ℝ) ≤ (9 * q) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (9 : ℝ) ^ (1 / 4 : ℝ) * q ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hq_pos.le
      _ ≤ 2 * q ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h9 (by positivity)
  -- Bound `A^{1/2} ≤ (q * ‖lam‖)^{1/4} + 2 * q^{1/4} + m^{1/2}`
  have hA_half : A ^ (1 / 2 : ℝ) ≤ (q * ‖lam‖) ^ (1 / 4 : ℝ) + 2 * q ^ (1 / 4 : ℝ) + m ^ (1 / 2 : ℝ) := by
    have htri : ‖lam - 1‖ ≤ ‖lam‖ + 1 := by
      calc ‖lam - 1‖ ≤ ‖lam‖ + ‖(1 : ℂ)‖ := norm_sub_le lam 1
        _ = ‖lam‖ + 1 := by simp
    have hq_lam : (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) ≤ (q * ‖lam‖) ^ (1 / 2 : ℝ) + q ^ (1 / 2 : ℝ) := by
      have h1 : q * ‖lam - 1‖ ≤ q * ‖lam‖ + q := by nlinarith [hq_pos]
      have h2 : ((q * ‖lam‖) ^ (1 / 2 : ℝ) + q ^ (1 / 2 : ℝ)) ^ 2 ≥ q * ‖lam‖ + q := by
        have ha : ((q * ‖lam‖) ^ (1 / 2 : ℝ)) ^ 2 = q * ‖lam‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hb : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
        have hnn : 0 ≤ (q * ‖lam‖) ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) := by positivity
        nlinarith
      have hsq : ((q * ‖lam - 1‖) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((q * ‖lam‖) ^ (1 / 2 : ℝ) + q ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; linarith
      have hnn1 : 0 ≤ (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) := by positivity
      have hnn2 : 0 ≤ (q * ‖lam‖) ^ (1 / 2 : ℝ) + q ^ (1 / 2 : ℝ) := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    have hq13_le : q ^ (1 / 3 : ℝ) ≤ q ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have hA_le : A ≤ (q * ‖lam‖) ^ (1 / 2 : ℝ) + 2 * q ^ (1 / 2 : ℝ) + m := by
      dsimp only [A]; linarith
    have hrhs_sq : ((q * ‖lam‖) ^ (1 / 4 : ℝ) + 2 * q ^ (1 / 4 : ℝ) + m ^ (1 / 2 : ℝ)) ^ 2 ≥
        (q * ‖lam‖) ^ (1 / 2 : ℝ) + 2 * q ^ (1 / 2 : ℝ) + m := by
      have ha : ((q * ‖lam‖) ^ (1 / 4 : ℝ)) ^ 2 = (q * ‖lam‖) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hb : (q ^ (1 / 4 : ℝ)) ^ 2 = q ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
      have hc : (m ^ (1 / 2 : ℝ)) ^ 2 = m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have h1 : 0 ≤ (q * ‖lam‖) ^ (1 / 4 : ℝ) := by positivity
      have h2 : 0 ≤ q ^ (1 / 4 : ℝ) := by positivity
      have h3 : 0 ≤ m ^ (1 / 2 : ℝ) := by positivity
      have h4 : 0 ≤ q ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have hsq : (A ^ (1 / 2 : ℝ)) ^ 2 ≤ ((q * ‖lam‖) ^ (1 / 4 : ℝ) + 2 * q ^ (1 / 4 : ℝ) + m ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num; linarith
    have hnn1 : 0 ≤ A ^ (1 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ (q * ‖lam‖) ^ (1 / 4 : ℝ) + 2 * q ^ (1 / 4 : ℝ) + m ^ (1 / 2 : ℝ) := by positivity
    nlinarith only [hsq, hnn1, hnn2]
  -- Term 1 bound: `l² * n * m^{-11/4} * A^{1/2} * q^{-1/4} * Zstar^{-3/4} ≤ 8`
  have hTerm1 : l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * A ^ (1 / 2 : ℝ) *
      q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) ≤ 8 := by
    have hZ_m38 : Zstar ^ (-(3 / 4 : ℝ)) ≤ q ^ (-(3 / 8 : ℝ)) := by
      rw [Real.rpow_neg hZ_pos.le, Real.rpow_neg hq_pos.le]
      have h1 : q ^ (3 / 8 : ℝ) = (q ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      rw [h1]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq_pos _) _)
        (Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) hZ_ge_q (by norm_num))
    -- `l² * n * m^{-11/4} ≤ l^{1/4}` (since `n ≤ m` and `l^{7/4} ≤ m^{7/4}`)
    have hlm1 : l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) ≤ l ^ (1 / 4 : ℝ) := by
      have hl2 : l ^ (2 : ℕ) = l ^ (1 / 4 : ℝ) * l ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num
      have h1 : l ^ (7 / 4 : ℝ) ≤ m ^ (7 / 4 : ℝ) := Real.rpow_le_rpow hl.le hm_ge_l (by norm_num)
      have hpow : m ^ (7 / 4 : ℝ) * m * m ^ (-(11 / 4 : ℝ)) = 1 := by
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one m]
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; norm_num
      rw [hl2]
      calc l ^ (1 / 4 : ℝ) * l ^ (7 / 4 : ℝ) * (n : ℝ) * m ^ (-(11 / 4 : ℝ))
          ≤ l ^ (1 / 4 : ℝ) * m ^ (7 / 4 : ℝ) * m * m ^ (-(11 / 4 : ℝ)) := by
            have hp := mul_le_mul h1 hm_ge_n hn_pos.le (by positivity)
            have hp2 := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hl.le (1 / 4 : ℝ))
            have hp3 := mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg hm_pos.le (-(11 / 4 : ℝ)))
            linarith
        _ = l ^ (1 / 4 : ℝ) * (m ^ (7 / 4 : ℝ) * m * m ^ (-(11 / 4 : ℝ))) := by ring
        _ = l ^ (1 / 4 : ℝ) := by rw [hpow, mul_one]
    -- `l² * n * m^{-11/4} * m^{1/2} ≤ l^{3/4}`
    have hlm2 : l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ) ≤ l ^ (3 / 4 : ℝ) := by
      have hl2 : l ^ (2 : ℕ) = l ^ (3 / 4 : ℝ) * l ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num
      have h1 : l ^ (5 / 4 : ℝ) ≤ m ^ (5 / 4 : ℝ) := Real.rpow_le_rpow hl.le hm_ge_l (by norm_num)
      have hpow : m ^ (5 / 4 : ℝ) * m * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ) = 1 := by
        conv_lhs => arg 1; arg 1; arg 2; rw [← Real.rpow_one m]
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; norm_num
      rw [hl2]
      calc l ^ (3 / 4 : ℝ) * l ^ (5 / 4 : ℝ) * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ)
          ≤ l ^ (3 / 4 : ℝ) * m ^ (5 / 4 : ℝ) * m * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ) := by
            have hp := mul_le_mul h1 hm_ge_n hn_pos.le (by positivity)
            have hp2 := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hl.le (3 / 4 : ℝ))
            have hp3 := mul_le_mul_of_nonneg_right hp2 (by positivity : 0 ≤ m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ))
            linarith
        _ = l ^ (3 / 4 : ℝ) * (m ^ (5 / 4 : ℝ) * m * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ)) := by ring
        _ = l ^ (3 / 4 : ℝ) := by rw [hpow, mul_one]
    -- Subterm 1a: `l^{1/4} * (q * ‖lam‖)^{1/4} * q^{-1/4} * Zstar^{-3/4} ≤ 2`
    have h1a : l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * (q * ‖lam‖) ^ (1 / 4 : ℝ) *
        q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) ≤ 2 := by
      by_cases hlam0 : ‖lam‖ = 0
      · rw [hlam0, mul_zero, Real.zero_rpow (by norm_num)]; norm_num
      · have hlam_pos : 0 < ‖lam‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hlam0)
        have hZ_lam : Zstar ^ (-(3 / 4 : ℝ)) ≤ q ^ (-(1 / 2 : ℝ)) * ‖lam‖ ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hZ_pos.le]
          have hpow : ((q ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ) = q ^ (1 / 2 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity), Real.mul_rpow (sq_nonneg q) hlam_pos.le,
                ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
          have hinv : (Zstar ^ (3 / 4 : ℝ))⁻¹ ≤ (q ^ (1 / 2 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ))⁻¹ := by
            rw [← hpow]
            exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _)
              (Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hZ_ge_lam (by norm_num))
          rw [mul_inv, ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg hlam_pos.le] at hinv
          exact hinv
        have hq_cancel : q ^ (1 / 12 : ℝ) * q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
          have : (1 / 12 : ℝ) + 1 / 4 + -(1 / 4) + -(1 / 2) = -(5 / 12 : ℝ) := by norm_num
          rw [this, Real.rpow_neg hq_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
        have hlam_cancel : ‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add hlam_pos]; norm_num
        calc l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * (q * ‖lam‖) ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))
            ≤ (2 * q ^ (1 / 12 : ℝ)) * (q ^ (1 / 4 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ)) * q ^ (-(1 / 4 : ℝ)) *
              (q ^ (-(1 / 2 : ℝ)) * ‖lam‖ ^ (-(1 / 4 : ℝ))) := by
              rw [← Real.mul_rpow hq_pos.le hlam_pos.le]
              have hp1 := mul_le_mul_of_nonneg_right (le_trans hlm1 hl_14) (by positivity : 0 ≤ (q * ‖lam‖) ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)))
              have hp2 := mul_le_mul hp1 hZ_lam (by positivity) (by positivity)
              linarith
          _ = 2 * (q ^ (1 / 12 : ℝ) * q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(1 / 2 : ℝ))) *
              (‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (-(1 / 4 : ℝ))) := by ring
          _ ≤ 2 * 1 * 1 := by rw [hlam_cancel]; linarith
          _ = 2 := by ring
    -- Subterm 1b: `l^{1/4} * (2 q^{1/4}) * q^{-1/4} * Zstar^{-3/4} ≤ 4`
    have h1b : l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * (2 * q ^ (1 / 4 : ℝ)) *
        q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) ≤ 4 := by
      have hq_cancel : q ^ (1 / 12 : ℝ) * q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        have : (1 / 12 : ℝ) + 1 / 4 + -(1 / 4) + -(3 / 8) = -(7 / 24 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hq_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
      calc l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * (2 * q ^ (1 / 4 : ℝ)) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))
          ≤ (2 * q ^ (1 / 12 : ℝ)) * (2 * q ^ (1 / 4 : ℝ)) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ)) := by
            have hp1 := mul_le_mul_of_nonneg_right (le_trans hlm1 hl_14) (by positivity : 0 ≤ (2 * q ^ (1 / 4 : ℝ)) * q ^ (-(1 / 4 : ℝ)))
            have hp2 := mul_le_mul hp1 hZ_m38 (by positivity) (by positivity)
            linarith
        _ = 4 * (q ^ (1 / 12 : ℝ) * q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ))) := by ring
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hq_cancel (by norm_num)
        _ = 4 := mul_one _
    -- Subterm 1c: `l^{3/4} * q^{-1/4} * Zstar^{-3/4} ≤ 2`
    have h1c : l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ) *
        q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) ≤ 2 := by
      have hq_cancel : q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        have : (1 / 4 : ℝ) + -(1 / 4) + -(3 / 8) = -(3 / 8 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hq_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
      calc l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * m ^ (1 / 2 : ℝ) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))
          ≤ (2 * q ^ (1 / 4 : ℝ)) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ)) := by
            have hp1 := mul_le_mul_of_nonneg_right (le_trans hlm2 hl_34) (by positivity : 0 ≤ q ^ (-(1 / 4 : ℝ)))
            exact mul_le_mul hp1 hZ_m38 (by positivity) (by positivity)
        _ = 2 * (q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ))) := by ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hq_cancel (by norm_num)
        _ = 2 := mul_one _
    have hsplit := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA_half (by positivity : 0 ≤ l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ))))
      (by positivity : 0 ≤ q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)))
    linarith
  -- Term 2 bound: `n * m^{-5/4} * q^{3/4} * A⁻¹ * Zstar^{-3/4} ≤ 2`
  have hTerm2 : (n : ℝ) * m ^ (-(5 / 4 : ℝ)) * q ^ (3 / 4 : ℝ) * A⁻¹ * Zstar ^ (-(3 / 4 : ℝ)) ≤ 2 := by
    have hnm : (n : ℝ) * m ^ (-(5 / 4 : ℝ)) ≤ 1 := by
      have h1 : m ^ (-(5 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow hn_pos.le hm_ge_n (by norm_num))
      have h2 : (n : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have h3 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
      calc (n : ℝ) * m ^ (-(5 / 4 : ℝ)) ≤ (n : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := h2
        _ ≤ 1 := h3
    by_cases hlam_half : (1 / 2 : ℝ) ≤ ‖lam‖
    · -- `‖lam‖ ≥ 1/2`: `A ≥ q^{1/3}` and `Zstar ≥ (q² / 2)^{1/3}`
      have hA_inv : A⁻¹ ≤ q ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hq_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hq_pos _) hA_ge_q13
      have hZ_inv : Zstar ^ (-(3 / 4 : ℝ)) ≤ 2 * q ^ (-(1 / 2 : ℝ)) := by
        have hZ2 : (q ^ 2 / 2) ^ (1 / 3 : ℝ) ≤ Zstar :=
          le_trans (Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)) hZ_ge_lam
        rw [Real.rpow_neg hZ_pos.le]
        have hpow : ((q ^ 2 / 2) ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * q ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), div_eq_mul_inv, Real.mul_rpow (sq_nonneg q) (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]
          norm_num; ring
        have hinv : (Zstar ^ (3 / 4 : ℝ))⁻¹ ≤ ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * q ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← hpow]
          exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _)
            (Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hZ2 (by norm_num))
        have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        have h214_eq : ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg (by norm_num), inv_inv]
        rw [mul_inv, h214_eq, ← Real.rpow_neg hq_pos.le] at hinv
        exact le_trans hinv (mul_le_mul_of_nonneg_right h214 (by positivity))
      have hq_le1 : q ^ (3 / 4 : ℝ) * q ^ (-(1 / 3 : ℝ)) * q ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        have : (3 / 4 : ℝ) + -(1 / 3) + -(1 / 2) = -(1 / 12 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hq_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
      calc (n : ℝ) * m ^ (-(5 / 4 : ℝ)) * q ^ (3 / 4 : ℝ) * A⁻¹ * Zstar ^ (-(3 / 4 : ℝ))
          ≤ 1 * q ^ (3 / 4 : ℝ) * q ^ (-(1 / 3 : ℝ)) * (2 * q ^ (-(1 / 2 : ℝ))) := by
            have hp1 := mul_le_mul_of_nonneg_right hnm (by positivity : 0 ≤ q ^ (3 / 4 : ℝ))
            have hp2 := mul_le_mul hp1 hA_inv (inv_nonneg.mpr hA_pos.le) (by positivity)
            exact mul_le_mul hp2 hZ_inv (by positivity) (by positivity)
        _ = 2 * (q ^ (3 / 4 : ℝ) * q ^ (-(1 / 3 : ℝ)) * q ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hq_le1 (by norm_num)
        _ = 2 := mul_one _
    · -- `‖lam‖ < 1/2`: `‖lam - 1‖ ≥ 1/2`, so `A ≥ (q / 2)^{1/2}` and `Zstar ≥ q^{1/2}`
      push Not at hlam_half
      have hlam1_ge : (1 / 2 : ℝ) ≤ ‖lam - 1‖ := by
        have htri : ‖(1 : ℂ)‖ - ‖lam‖ ≤ ‖(1 : ℂ) - lam‖ := norm_sub_norm_le 1 lam
        rw [norm_one, norm_sub_rev] at htri
        linarith
      have hA_inv : A⁻¹ ≤ 2 * q ^ (-(1 / 2 : ℝ)) := by
        have hA2 : (q / 2) ^ (1 / 2 : ℝ) ≤ A :=
          le_trans (Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)) hA_ge_lam
        have hinv : A⁻¹ ≤ ((q / 2) ^ (1 / 2 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hA2
        have hpow : ((q / 2) ^ (1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hq_pos.le (by norm_num), Real.inv_rpow (by norm_num),
              mul_inv, inv_inv, ← Real.rpow_neg hq_pos.le]; ring
        have h212 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        rw [hpow] at hinv
        exact le_trans hinv (mul_le_mul_of_nonneg_right h212 (by positivity))
      have hZ_inv : Zstar ^ (-(3 / 4 : ℝ)) ≤ q ^ (-(3 / 8 : ℝ)) := by
        rw [Real.rpow_neg hZ_pos.le, Real.rpow_neg hq_pos.le]
        have h1 : q ^ (3 / 8 : ℝ) = (q ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]; norm_num
        rw [h1]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq_pos _) _)
          (Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) hZ_ge_q (by norm_num))
      have hq_le1 : q ^ (3 / 4 : ℝ) * q ^ (-(1 / 2 : ℝ)) * q ^ (-(3 / 8 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        have : (3 / 4 : ℝ) + -(1 / 2) + -(3 / 8) = -(1 / 8 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hq_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
      calc (n : ℝ) * m ^ (-(5 / 4 : ℝ)) * q ^ (3 / 4 : ℝ) * A⁻¹ * Zstar ^ (-(3 / 4 : ℝ))
          ≤ 1 * q ^ (3 / 4 : ℝ) * (2 * q ^ (-(1 / 2 : ℝ))) * q ^ (-(3 / 8 : ℝ)) := by
            have hp1 := mul_le_mul_of_nonneg_right hnm (by positivity : 0 ≤ q ^ (3 / 4 : ℝ))
            have hp2 := mul_le_mul hp1 hA_inv (inv_nonneg.mpr hA_pos.le) (by positivity)
            exact mul_le_mul hp2 hZ_inv (by positivity) (by positivity)
        _ = 2 * (q ^ (3 / 4 : ℝ) * q ^ (-(1 / 2 : ℝ)) * q ^ (-(3 / 8 : ℝ))) := by ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hq_le1 (by norm_num)
        _ = 2 := mul_one _
  -- Combine Term 1 and Term 2 to get `beta * Se ≤ 10 * C_cwz² * S_val`
  have hbetaSe : beta * Se ≤ 10 * C_cwz ^ 2 * S_val := by
    have hm1 : m ^ (5 / 4 : ℝ) * m ^ (-4 : ℝ) = m ^ (-(11 / 4 : ℝ)) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hm2 : m ^ (5 / 4 : ℝ) * m ^ (-(5 / 2 : ℝ)) = m ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hA1 : A * A ^ (-(1 / 2 : ℝ)) = A ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA_pos]; norm_num
    have hA2 : A * A ^ (-2 : ℝ) = A⁻¹ := by
      conv_lhs => arg 1; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA_pos]; norm_num; rw [Real.rpow_neg_one]
    have hq_inv : (q ^ (1 / 4 : ℝ))⁻¹ = q ^ (-(1 / 4 : ℝ)) := (Real.rpow_neg hq_pos.le _).symm
    have hZ_inv : (Zstar ^ (3 / 4 : ℝ))⁻¹ = Zstar ^ (-(3 / 4 : ℝ)) := (Real.rpow_neg hZ_pos.le _).symm
    have hq34 : (l / ν) * (q ^ (1 / 4 : ℝ))⁻¹ = q ^ (3 / 4 : ℝ) := by
      change q * (q ^ (1 / 4 : ℝ))⁻¹ = q ^ (3 / 4 : ℝ)
      rw [hq_inv]
      conv_lhs => arg 1; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq_pos]; norm_num
    have hprod : beta * Se ≤
        C_cwz ^ 2 * S_val *
          (l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * A ^ (1 / 2 : ℝ) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) +
           (n : ℝ) * m ^ (-(5 / 4 : ℝ)) * q ^ (3 / 4 : ℝ) * A⁻¹ * Zstar ^ (-(3 / 4 : ℝ))) := by
      have h1 := mul_le_mul hBeta hSe hSe_nn (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      have hν_ne : ν ≠ 0 := hν.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hq_ne : q ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
      have hZ_ne : Zstar ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hZ_pos _).ne'
      rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, hq_inv, hZ_inv]
      have hsub1 : A * m ^ (5 / 4 : ℝ) * S_val * (ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))) *
          (ν * l ^ 2 * (n : ℝ) ^ 2 * m ^ (-4 : ℝ) * A ^ (-(1 / 2 : ℝ))) =
          S_val * (l ^ 2 * (n : ℝ) * m ^ (-(11 / 4 : ℝ)) * A ^ (1 / 2 : ℝ) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))) := by
        calc _ = S_val * (ν⁻¹ * ν) * ((n : ℝ)⁻¹ * (n : ℝ) ^ 2) * l ^ 2 *
              (m ^ (5 / 4 : ℝ) * m ^ (-4 : ℝ)) * (A * A ^ (-(1 / 2 : ℝ))) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) := by ring
          _ = S_val * 1 * (n : ℝ) * l ^ 2 * m ^ (-(11 / 4 : ℝ)) * A ^ (1 / 2 : ℝ) * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) := by
              rw [inv_mul_cancel₀ hν_ne, show (n : ℝ)⁻¹ * (n : ℝ) ^ 2 = (n : ℝ) by field_simp [hn_ne], hm1, hA1]
          _ = _ := by ring
      have hsub2 : A * m ^ (5 / 4 : ℝ) * S_val * (ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))) *
          ((n : ℝ) ^ 2 * l * m ^ (-(5 / 2 : ℝ)) * A ^ (-2 : ℝ)) =
          S_val * ((n : ℝ) * m ^ (-(5 / 4 : ℝ)) * q ^ (3 / 4 : ℝ) * A⁻¹ * Zstar ^ (-(3 / 4 : ℝ))) := by
        calc _ = S_val * ((n : ℝ)⁻¹ * (n : ℝ) ^ 2) * (m ^ (5 / 4 : ℝ) * m ^ (-(5 / 2 : ℝ))) *
              ((l / ν) * (q ^ (1 / 4 : ℝ))⁻¹) * (A * A ^ (-2 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ)) := by
              rw [hq_inv, div_eq_mul_inv]; ring
          _ = S_val * (n : ℝ) * m ^ (-(5 / 4 : ℝ)) * q ^ (3 / 4 : ℝ) * A⁻¹ * Zstar ^ (-(3 / 4 : ℝ)) := by
              rw [show (n : ℝ)⁻¹ * (n : ℝ) ^ 2 = (n : ℝ) by field_simp [hn_ne], hm2, hq34, hA2]
          _ = _ := by ring
      calc C_cwz * A * m ^ (5 / 4 : ℝ) * S_val * (ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))) *
            (C_cwz * (ν * l ^ 2 * (n : ℝ) ^ 2 * m ^ (-4 : ℝ) * A ^ (-(1 / 2 : ℝ)) +
              (n : ℝ) ^ 2 * l * m ^ (-(5 / 2 : ℝ)) * A ^ (-2 : ℝ)))
          = C_cwz ^ 2 *
            (A * m ^ (5 / 4 : ℝ) * S_val * (ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))) *
              (ν * l ^ 2 * (n : ℝ) ^ 2 * m ^ (-4 : ℝ) * A ^ (-(1 / 2 : ℝ))) +
             A * m ^ (5 / 4 : ℝ) * S_val * (ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * Zstar ^ (-(3 / 4 : ℝ))) *
              ((n : ℝ) ^ 2 * l * m ^ (-(5 / 2 : ℝ)) * A ^ (-2 : ℝ))) := by ring
        _ = _ := by rw [hsub1, hsub2]; ring
    calc beta * Se ≤ C_cwz ^ 2 * S_val * (8 + 2) :=
          le_trans hprod (mul_le_mul_of_nonneg_left (add_le_add hTerm1 hTerm2) (by positivity))
      _ = 10 * C_cwz ^ 2 * S_val := by ring
  refine ⟨hbetaSe, ?_⟩
  have hcomb : beta * normErr ≤ 10 * C_cwz ^ 3 * S_val / (ν * Zstar) := by
    calc beta * normErr ≤ beta * (C_cwz * Se / (ν * Zstar)) := mul_le_mul_of_nonneg_left hErr hbeta_nn
      _ = C_cwz * (beta * Se) / (ν * Zstar) := by ring
      _ ≤ C_cwz * (10 * C_cwz ^ 2 * S_val) / (ν * Zstar) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbetaSe hC.le) (by positivity)
      _ = 10 * C_cwz ^ 3 * S_val / (ν * Zstar) := by ring
  have hrhs : (C_cwz + 10 * C_cwz ^ 3) * S_val / (ν * Zstar) =
      C_cwz * S_val / (ν * Zstar) + 10 * C_cwz ^ 3 * S_val / (ν * Zstar) := by ring
  linarith

/-! ## 2. Pointwise Coercivity Weight, 1D Hardy, Exponential Integral, and Lemma 4.2 -/

/-- Pointwise algebraic inequality behind coercivity of `-𝒟`:
    `2 r² l² n² / (n² + r² l²)² ≤ 1 / 2`. -/
lemma coercivity_weight_le_half (n : ℕ) (l r : ℝ) (hn : 1 ≤ n) :
    2 * r ^ 2 * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2 ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hden : 0 < ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg ((n : ℝ) ^ 2 - r ^ 2 * l ^ 2)]

/-- Pointwise bound on `a(r) = 2 r l² / (n² + r² l²)`:
    (i) for `r ∈ [0, 1]`, `a(r) ≤ 2 l² / n²`;
    (ii) for `r ∈ [1/2, 1]`, `a(r) ≤ 4`;
    (iii) for `r ≥ 0`, `a(r) ≤ l / n`. -/
lemma coeff_a_bounds {n : ℕ} {l r : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ l) (hr0 : 0 ≤ r) :
    let a := 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)
    (r ≤ 1 → a ≤ 2 * l ^ 2 / (n : ℝ) ^ 2) ∧
    (1 / 2 ≤ r → a ≤ 4) ∧
    a ≤ l / (n : ℝ) := by
  intro a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hr1
    dsimp only [a]
    rw [div_le_div_iff₀ hden (sq_pos_of_pos hn_pos)]
    have h1 : r * (2 * l ^ 2 * (n : ℝ) ^ 2) ≤ 1 * (2 * l ^ 2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hr1 (by positivity)
    nlinarith [sq_nonneg (r * l ^ 2)]
  · intro hr_half
    dsimp only [a]
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg l]
  · dsimp only [a]
    rw [div_le_div_iff₀ hden hn_pos]
    nlinarith [sq_nonneg ((n : ℝ) - r * l)]

/-- Exponential weight integral from (4.3): integrating `F(ρ) = ∫₀^ρ r ‖U_a‖² dr` against `2(1 - ρ)`
    gives `∫₀¹ (1 - r)² r ‖U_a(r)‖² dr ≤ (2 * C / c²) * A⁻³`. -/
theorem exp_weight_integral {Ua : ℝ → ℂ} {C c A : ℝ}
    (hUa : ContDiff ℝ ∞ Ua) (hC : 0 < C) (hc : 0 < c) (hA : 0 < A)
    (h43 : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      ∫ r in Set.Ioo (0 : ℝ) ρ, r * ‖Ua r‖ ^ 2 ≤ C * A⁻¹ * Real.exp (-c * (1 - ρ) * A)) :
    ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2) ≤ (2 * C / c ^ 2) * A ^ (-3 : ℝ) := by
  let g : ℝ → ℝ := fun r => r * ‖Ua r‖ ^ 2
  have hg_cont : Continuous g := by
    have hc1 : Continuous Ua := hUa.continuous
    fun_prop
  let F : ℝ → ℝ := fun ρ => ∫ r in (0 : ℝ)..ρ, g r
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun r => (hF_deriv r).continuousAt
  have hprod_deriv : ∀ r : ℝ,
      HasDerivAt (fun t => (1 - t) ^ 2 * F t) (-2 * (1 - r) * F r + (1 - r) ^ 2 * g r) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - r) ^ 1 * (-1)) r :=
      (hasDerivAt_one_sub r).pow 2
    have hm := h1.mul (hF_deriv r)
    convert hm using 1; ring
  have hint_deriv : IntervalIntegrable (fun r => -2 * (1 - r) * F r + (1 - r) ^ 2 * g r) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1; fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hprod_deriv r) hint_deriv
  simp only [sub_self, zero_pow two_ne_zero, zero_mul, F, intervalIntegral.integral_same, mul_zero, sub_zero] at hFTC
  have hibp : (∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * g r) = ∫ r in (0 : ℝ)..1, 2 * (1 - r) * F r := by
    have h1 : IntervalIntegrable (fun r => -2 * (1 - r) * F r) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have h2 : IntervalIntegrable (fun r => (1 - r) ^ 2 * g r) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_add h1 h2] at hFTC
    have hneg : (∫ r in (0 : ℝ)..1, -2 * (1 - r) * F r) = -(∫ r in (0 : ℝ)..1, 2 * (1 - r) * F r) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext r; ring
    linarith
  -- Convert `Ioo` integral to `0..1`
  have hIoo_eq : (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ 2 * g r) = ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * g r := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo_eq, hibp]
  -- Bound `F r ≤ C * A⁻¹ * exp(-c * (1 - r) * A)` on `(0, 1]`
  have hF_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, 2 * (1 - r) * F r ≤
      2 * C * A⁻¹ * ((1 - r) * Real.exp (-c * A * (1 - r))) := by
    intro r hr
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    rcases hr.1.eq_or_lt with rfl | hr_pos
    · simp only [F, intervalIntegral.integral_same, mul_zero]; positivity
    · have hFr : F r = ∫ t in Set.Ioo (0 : ℝ) r, g t := by
        dsimp only [F]; rw [intervalIntegral.integral_of_le hr_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hbound := h43 r ⟨hr_pos, hr.2⟩
      rw [← hFr] at hbound
      calc 2 * (1 - r) * F r ≤ 2 * (1 - r) * (C * A⁻¹ * Real.exp (-c * (1 - r) * A)) :=
            mul_le_mul_of_nonneg_left hbound (by linarith)
        _ = 2 * C * A⁻¹ * ((1 - r) * Real.exp (-c * A * (1 - r))) := by
            rw [show -c * (1 - r) * A = -c * A * (1 - r) by ring]; ring
  have hmono : (∫ r in (0 : ℝ)..1, 2 * (1 - r) * F r) ≤
      ∫ r in (0 : ℝ)..1, 2 * C * A⁻¹ * ((1 - r) * Real.exp (-c * A * (1 - r))) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) hF_le
  -- Evaluate `∫₀¹ (1 - r) * exp(-α (1 - r)) dr = α⁻² * (1 - (1 + α) exp(-α)) ≤ α⁻²`
  let α := c * A
  have hα : 0 < α := mul_pos hc hA
  have hantideriv : ∀ r : ℝ,
      HasDerivAt (fun t => ((α * (1 - t) + 1) / α ^ 2) * Real.exp (-α * (1 - t)))
        ((1 - r) * Real.exp (-α * (1 - r))) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ => (α * (1 - t) + 1) / α ^ 2) (-1 / α) r := by
      have ha : HasDerivAt (fun t : ℝ => α * (1 - t) + 1) (-α) r := by
        convert ((hasDerivAt_one_sub r).const_mul α).add (hasDerivAt_const r (1 : ℝ)) using 1; ring
      convert ha.div_const (α ^ 2) using 1
      field_simp [hα.ne']
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-α * (1 - t))) (α * Real.exp (-α * (1 - r))) r := by
      have hs : HasDerivAt (fun t : ℝ => -α * (1 - t)) α r := by
        convert (hasDerivAt_one_sub r).const_mul (-α) using 1; ring
      simpa [mul_comm] using hs.exp
    convert h1.mul h2 using 1
    field_simp [hα.ne']; ring
  have heval : (∫ r in (0 : ℝ)..1, (1 - r) * Real.exp (-α * (1 - r))) ≤ α ^ (-2 : ℝ) := by
    have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hantideriv r)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hFTC2]
    simp only [sub_self, mul_zero, zero_add, Real.exp_zero, mul_one, sub_zero]
    have hpos_term : 0 ≤ (α + 1) / α ^ 2 * Real.exp (-α) := by positivity
    have hinv2 : 1 / α ^ 2 = α ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hα.le, one_div]; norm_num
    linarith
  have hpow3 : A⁻¹ * (c * A) ^ (-2 : ℝ) = c ^ (-2 : ℝ) * A ^ (-3 : ℝ) := by
    rw [Real.mul_rpow hc.le hA.le, ← Real.rpow_neg_one A]
    calc A ^ (-1 : ℝ) * (c ^ (-2 : ℝ) * A ^ (-2 : ℝ))
        = c ^ (-2 : ℝ) * (A ^ (-1 : ℝ) * A ^ (-2 : ℝ)) := by ring
      _ = c ^ (-2 : ℝ) * A ^ (-3 : ℝ) := by rw [← Real.rpow_add hA]; norm_num
  have hc2 : 2 * C * c ^ (-2 : ℝ) = 2 * C / c ^ 2 := by
    rw [Real.rpow_neg hc.le, div_eq_mul_inv]; norm_num
  have hmono_α : (∫ r in (0 : ℝ)..1, 2 * (1 - r) * F r) ≤
      ∫ r in (0 : ℝ)..1, 2 * C * A⁻¹ * ((1 - r) * Real.exp (-α * (1 - r))) := by
    have h_eq : ∀ r : ℝ, -c * A * (1 - r) = -α * (1 - r) := fun r => by dsimp only [α]; ring
    simpa only [h_eq] using hmono
  calc (∫ r in (0 : ℝ)..1, 2 * (1 - r) * F r)
      ≤ ∫ r in (0 : ℝ)..1, 2 * C * A⁻¹ * ((1 - r) * Real.exp (-α * (1 - r))) := hmono_α
    _ = 2 * C * A⁻¹ * ∫ r in (0 : ℝ)..1, (1 - r) * Real.exp (-α * (1 - r)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * C * A⁻¹ * α ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left heval (by positivity)
    _ = 2 * C * (A⁻¹ * (c * A) ^ (-2 : ℝ)) := by ring
    _ = (2 * C / c ^ 2) * A ^ (-3 : ℝ) := by rw [hpow3, ← mul_assoc, hc2]

/-- **1D Hardy inequality on `(1/2, 1)`** for `ContDiff ℝ ∞ w` with `w 1 = 0`:
    `∫_{1/2}^1 r ‖w r‖² / (1 - r)² dr ≤ 8 ∫_{1/2}^1 r ‖deriv w r‖² dr`. -/
theorem hardy_half_one {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hw1 : w 1 = 0) :
    ∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ‖w r‖ ^ 2 / (1 - r) ^ 2 ≤
      8 * ∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ‖deriv w r‖ ^ 2 := by
  -- Step 1: On `[1/2, 1 - ε]` (for `0 < ε < 1/2`), FTC on `‖w r‖² / (1 - r)` gives
  -- `∫_{1/2}^{1-ε} ‖w r‖² / (1 - r)² ≤ 4 ∫_{1/2}^{1-ε} ‖deriv w r‖² + 2 ‖w (1 - ε)‖² / ε`.
  have hw_deriv : ∀ r : ℝ, HasDerivAt w (deriv w r) r := fun r =>
    (hw.differentiable (by simp) r).hasDerivAt
  have hnorm_sq_deriv : ∀ r : ℝ, HasDerivAt (fun t => ‖w t‖ ^ 2) (2 * (conj (w r) * deriv w r).re) r := by
    intro r
    have h1 := (hw_deriv r).norm_sq
    convert h1 using 1
    simp [Complex.inner, mul_comm]
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∫ r in (1 / 2 : ℝ)..(1 - ε), ‖w r‖ ^ 2 / (1 - r) ^ 2) ≤
        4 * (∫ r in (1 / 2 : ℝ)..(1 - ε), ‖deriv w r‖ ^ 2) + 2 * (‖w (1 - ε)‖ ^ 2 / ε) := by
    intro ε hε hε_half
    have hsub_ne : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) (1 - ε), 1 - r ≠ 0 := by
      intro r hr
      rw [Set.uIcc_of_le (by linarith)] at hr
      linarith [hr.2]
    have hquot_deriv : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) (1 - ε),
        HasDerivAt (fun t => ‖w t‖ ^ 2 / (1 - t))
          (2 * (conj (w r) * deriv w r).re / (1 - r) + ‖w r‖ ^ 2 / (1 - r) ^ 2) r := by
      intro r hr
      have hne := hsub_ne r hr
      have hd1 := hnorm_sq_deriv r
      have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) r := hasDerivAt_one_sub r
      convert hd1.div hd2 hne using 1
      field_simp [hne]; ring
    have hcont_on : ContinuousOn (fun r => 2 * (conj (w r) * deriv w r).re / (1 - r) + ‖w r‖ ^ 2 / (1 - r) ^ 2)
        (Set.uIcc (1 / 2 : ℝ) (1 - ε)) := by
      have hc1 : Continuous w := hw.continuous
      have hc2 : Continuous (deriv w) := (contDiff_infty_iff_deriv.mp hw).2.continuous
      refine ContinuousOn.add ?_ ?_
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) hsub_ne
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => pow_ne_zero 2 (hsub_ne r hr)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hquot_deriv hcont_on.intervalIntegrable
    -- Pointwise Cauchy-Schwarz / Young: `(1/2) ‖w r‖² / (1-r)² ≤ (integrand) + 2 ‖deriv w r‖²`
    have hpt : ∀ r ∈ Set.Icc (1 / 2 : ℝ) (1 - ε),
        (1 / 2 : ℝ) * (‖w r‖ ^ 2 / (1 - r) ^ 2) ≤
          (2 * (conj (w r) * deriv w r).re / (1 - r) + ‖w r‖ ^ 2 / (1 - r) ^ 2) + 2 * ‖deriv w r‖ ^ 2 := by
      intro r hr
      have h1r : 0 < 1 - r := by linarith [hr.2]
      have hre : -(‖w r‖ * ‖deriv w r‖) ≤ (conj (w r) * deriv w r).re := by
        have h1 : |(conj (w r) * deriv w r).re| ≤ ‖conj (w r) * deriv w r‖ := Complex.abs_re_le_norm _
        rw [norm_mul, RCLike.norm_conj] at h1
        exact neg_le_of_abs_le h1
      have hAM : 0 ≤ (‖w r‖ / (2 * (1 - r)) - 2 * ‖deriv w r‖) ^ 2 := sq_nonneg _
      have hAM2 : 2 * (‖w r‖ * ‖deriv w r‖) / (1 - r) ≤
          (1 / 2 : ℝ) * (‖w r‖ ^ 2 / (1 - r) ^ 2) + 2 * ‖deriv w r‖ ^ 2 := by
        have hexp : (‖w r‖ / (2 * (1 - r)) - 2 * ‖deriv w r‖) ^ 2 =
            (1 / 4 : ℝ) * (‖w r‖ ^ 2 / (1 - r) ^ 2) - 2 * (‖w r‖ * ‖deriv w r‖) / (1 - r) + 4 * ‖deriv w r‖ ^ 2 := by
          field_simp [h1r.ne']; ring
        have hsq2 : 0 ≤ (‖w r‖ / (Real.sqrt 2 * (1 - r)) - Real.sqrt 2 * ‖deriv w r‖) ^ 2 := sq_nonneg _
        have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hexp2 : (‖w r‖ / (Real.sqrt 2 * (1 - r)) - Real.sqrt 2 * ‖deriv w r‖) ^ 2 =
            (1 / 2 : ℝ) * (‖w r‖ ^ 2 / (1 - r) ^ 2) - 2 * (‖w r‖ * ‖deriv w r‖) / (1 - r) + 2 * ‖deriv w r‖ ^ 2 := by
          field_simp [h1r.ne', hrt2_pos.ne']
          rw [hrt2]; ring
        linarith
      have hdiv : -(2 * (‖w r‖ * ‖deriv w r‖) / (1 - r)) ≤ 2 * (conj (w r) * deriv w r).re / (1 - r) := by
        rw [← neg_div, div_le_div_iff_of_pos_right h1r]
        linarith
      linarith
    have hc_deriv : Continuous (deriv w) := (contDiff_infty_iff_deriv.mp hw).2.continuous
    have hint1 : IntervalIntegrable (fun r => (1 / 2 : ℝ) * (‖w r‖ ^ 2 / (1 - r) ^ 2)) volume (1 / 2) (1 - ε) := by
      refine ContinuousOn.intervalIntegrable ?_
      have hc1 : Continuous w := hw.continuous
      exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => pow_ne_zero 2 (hsub_ne r hr))
    have hint2 : IntervalIntegrable (fun r => 2 * ‖deriv w r‖ ^ 2) volume (1 / 2) (1 - ε) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint1 (hcont_on.intervalIntegrable.add hint2) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hcont_on.intervalIntegrable hint2,
        hFTC, intervalIntegral.integral_const_mul] at hmono
    have hsub1 : 1 - (1 - ε) = ε := by ring
    have hsub2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub1, hsub2] at hmono
    have hnn : 0 ≤ ‖w (1 / 2)‖ ^ 2 / (1 / 2 : ℝ) := by positivity
    linarith
  -- Step 2: Uniform bound `‖w r‖ / (1 - r) ≤ M` on `[1/2, 1)` by MVT (`w 1 = 0`), giving integrability on `(1/2, 1)`
  have hc_deriv : Continuous (deriv w) := (contDiff_infty_iff_deriv.mp hw).2.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc_deriv.continuousOn (s := Set.Icc (1 / 2 : ℝ) 1))
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM (1 / 2) ⟨le_rfl, by norm_num⟩)
  have hMVT : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, ‖w r‖ ≤ M * (1 - r) := by
    intro r hr
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := w) (f' := deriv w) (s := Set.Icc (1 / 2 : ℝ) 1) (C := M)
      (fun x _ => (hw_deriv x).hasDerivWithinAt) (fun x hx => hM x hx) (convex_Icc _ _)
      (right_mem_Icc.mpr (by norm_num)) hr
    rw [hw1, sub_zero, Real.norm_eq_abs, abs_of_nonpos (by linarith [hr.2])] at h1
    linarith
  -- Therefore `‖w (1 - ε)‖² / ε ≤ M² * ε → 0` as `ε → 0⁺`
  -- And `r ↦ ‖w r‖² / (1 - r)²` is integrable on `(1/2, 1)` (dominated by `M²`)!
  have hint_full : IntegrableOn (fun r => ‖w r‖ ^ 2 / (1 - r) ^ 2) (Set.Ioo (1 / 2 : ℝ) 1) := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M ^ 2)) ?_ ?_
    · have hc1 : Continuous w := hw.continuous
      exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr =>
        pow_ne_zero 2 (by linarith [hr.2])).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h1r : 0 < 1 - r := by linarith [hr.2]
      have hle := hMVT r (Set.Ioo_subset_Icc_self hr)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ (sq_pos_of_pos h1r)]
      nlinarith [norm_nonneg (w r)]
  -- Step 3: Split `(1/2, 1) = (1/2, 1 - ε] ∪ (1 - ε, 1)` and let `ε → 0⁺`
  have hfull_4 : (∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2) ≤
      4 * ∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖deriv w r‖ ^ 2 := by
    by_contra hgt
    push Not at hgt
    set gap := (∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2) -
        4 * ∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖deriv w r‖ ^ 2
    have hgap : 0 < gap := sub_pos.mpr hgt
    let ε : ℝ := min (1 / 4) (gap / (6 * (M ^ 2 + 1)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap (by positivity))
    have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_bound_here := hε_bound ε hε_pos hε_half
    have hsplit : (∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2) =
        (∫ r in Set.Ioc (1 / 2 : ℝ) (1 - ε), ‖w r‖ ^ 2 / (1 - r) ^ 2) +
        (∫ r in Set.Ioc (1 - ε) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hU : Set.Ioc (1 / 2 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) (1 - ε) ∪ Set.Ioc (1 - ε) 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
      have hdisj : Disjoint (Set.Ioc (1 / 2 : ℝ) (1 - ε)) (Set.Ioc (1 - ε) 1) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hint_Ioc : IntegrableOn (fun r => ‖w r‖ ^ 2 / (1 - r) ^ 2) (Set.Ioc (1 / 2 : ℝ) 1) :=
        (integrableOn_Ioo_iff_integrableOn_Ioc).mp hint_full
      rw [hU, setIntegral_union hdisj measurableSet_Ioc
        (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
        (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left (by linarith)))]
    have htail : (∫ r in Set.Ioc (1 - ε) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2) ≤ M ^ 2 * ε := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hint_Ioo : IntegrableOn (fun r => ‖w r‖ ^ 2 / (1 - r) ^ 2) (Set.Ioo (1 - ε) 1) :=
        hint_full.mono_set (Set.Ioo_subset_Ioo_left (by linarith))
      have hmono : (∫ r in Set.Ioo (1 - ε) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2) ≤ ∫ _ in Set.Ioo (1 - ε) 1, M ^ 2 := by
        refine setIntegral_mono_on hint_Ioo (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo ?_
        intro r hr
        have h1r : 0 < 1 - r := sub_pos.mpr hr.2
        have hle := hMVT r ⟨by linarith [hr.1], hr.2.le⟩
        rw [div_le_iff₀ (sq_pos_of_pos h1r)]
        nlinarith [norm_nonneg (w r)]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at hmono
      have : 1 - (1 - ε) = ε := by ring
      rw [this, mul_comm] at hmono
      exact hmono
    have hderiv_sub : (∫ r in (1 / 2 : ℝ)..(1 - ε), ‖deriv w r‖ ^ 2) ≤
        ∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖deriv w r‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set (Continuous.integrableOn_Ioc (by fun_prop))
        (Eventually.of_forall fun r => sq_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith)))
    have hbd_ε : 2 * (‖w (1 - ε)‖ ^ 2 / ε) ≤ 2 * M ^ 2 * ε := by
      have hle := hMVT (1 - ε) ⟨by linarith, by linarith⟩
      have hsub : 1 - (1 - ε) = ε := by ring
      rw [hsub] at hle
      have hsq : ‖w (1 - ε)‖ ^ 2 ≤ M ^ 2 * ε ^ 2 := by nlinarith [norm_nonneg (w (1 - ε))]
      have hdiv : ‖w (1 - ε)‖ ^ 2 / ε ≤ M ^ 2 * ε := by
        rw [div_le_iff₀ hε_pos]; nlinarith
      linarith
    have hleft_eq : (∫ r in (1 / 2 : ℝ)..(1 - ε), ‖w r‖ ^ 2 / (1 - r) ^ 2) =
        ∫ r in Set.Ioc (1 / 2 : ℝ) (1 - ε), ‖w r‖ ^ 2 / (1 - r) ^ 2 :=
      intervalIntegral.integral_of_le (by linarith)
    have h3M : 3 * M ^ 2 * ε < gap := by
      have hε_le : ε ≤ gap / (6 * (M ^ 2 + 1)) := min_le_right _ _
      have h1 : 3 * M ^ 2 * ε ≤ 3 * M ^ 2 * (gap / (6 * (M ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left hε_le (by positivity)
      have h2 : 3 * M ^ 2 * (gap / (6 * (M ^ 2 + 1))) < gap := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (M ^ 2 + 1))]
        nlinarith [sq_nonneg M]
      linarith
    linarith
  -- Convert `‖w r‖² / (1 - r)²` to `r * ‖w r‖² / (1 - r)²` using `1/2 ≤ r ≤ 1`
  have h1 : (∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ‖w r‖ ^ 2 / (1 - r) ^ 2) ≤
      ∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖w r‖ ^ 2 / (1 - r) ^ 2 := by
    refine setIntegral_mono_on ?_ hint_full measurableSet_Ioo ?_
    · refine hint_full.mono' ?_ ?_
      · have := hw.continuous
        exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr =>
          pow_ne_zero 2 (by linarith [hr.2])).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr_pos : 0 < r := lt_trans (by norm_num) hr.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r * ‖w r‖ ^ 2 / (1 - r) ^ 2)]
        have : r * ‖w r‖ ^ 2 ≤ 1 * ‖w r‖ ^ 2 := mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg _)
        rw [one_mul] at this
        exact div_le_div_of_nonneg_right this (sq_nonneg _)
    · intro r hr
      have : r * ‖w r‖ ^ 2 ≤ 1 * ‖w r‖ ^ 2 := mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg _)
      rw [one_mul] at this
      exact div_le_div_of_nonneg_right this (sq_nonneg _)
  have h2 : (∫ r in Set.Ioo (1 / 2 : ℝ) 1, ‖deriv w r‖ ^ 2) ≤
      2 * ∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ‖deriv w r‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (cont_intOn_Ioo (by fun_prop))
      (cont_intOn_Ioo (by fun_prop)) measurableSet_Ioo ?_
    intro r hr
    nlinarith [hr.1, sq_nonneg ‖deriv w r‖]
  linarith

/-- Radial operator `𝒟 w = w'' + (1/r - a(r)) w' - (n²/r² + l²) w`. -/
def radDop (n : ℕ) (l : ℝ) (w : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv w) r +
    (1 / (r : ℂ) - (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2))) * deriv w r -
    (((n : ℂ) ^ 2 / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) * w r)

set_option maxHeartbeats 600000 in
/-- **Coercivity of `-𝒟`**: For any `ContDiff ℝ ∞ w` with `w 0 = 0` and `w 1 = 0` and `n ≥ 1`,
    `(1/2) * E_m(w)² ≤ ∫₀¹ (-(r * (conj (w r) * 𝒟 w r).re)) dr`. -/
theorem coercivity_D_op {n : ℕ} {l : ℝ} {w f : ℝ → ℂ}
    (hn : 1 ≤ n) (hw : ContDiff ℝ ∞ w) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (heq : ∀ r ∈ Set.Ioo (0 : ℝ) 1, radDop n l w r = f r) :
    (1 / 2 : ℝ) * (∫ r in Set.Ioo (0 : ℝ) 1,
        r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, -(r * (conj (w r) * f r).re) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw_d1 : ∀ r : ℝ, HasDerivAt w (deriv w r) r := fun r => (hw.differentiable (by simp) r).hasDerivAt
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have hw_d2 : ∀ r : ℝ, HasDerivAt (deriv w) (deriv (deriv w) r) r := fun r =>
    (hw'.differentiable (by simp) r).hasDerivAt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw'.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hM0_nn : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl, zero_le_one⟩)
  have hMVT0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖w r‖ ≤ M0 * r := by
    intro r hr
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := w) (f' := deriv w) (s := Set.Icc (0 : ℝ) 1) (C := M0)
      (fun x _ => (hw_d1 x).hasDerivWithinAt) (fun x hx => hM0 x hx) (convex_Icc _ _)
      (left_mem_Icc.mpr zero_le_one) hr
    rw [hw0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1] at h1
    exact h1
  have hint_en : IntegrableOn (fun r => r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2)
      (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun r => r * ‖deriv w r‖ ^ 2 + l ^ 2 * r * ‖w r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
      cont_intOn_Ioo (by have := hw.continuous; have := hw'.continuous; fun_prop)
    have h2 : IntegrableOn (fun r => (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (n : ℝ) ^ 2 * M0 ^ 2)) ?_ ?_
      · have := hw.continuous
        exact (ContinuousOn.mul (ContinuousOn.div continuousOn_const continuousOn_id
            fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) => hr.1.ne')
          (by fun_prop)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr_pos : 0 < r := hr.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hle := hMVT0 r (Set.Ioo_subset_Icc_self hr)
        have hsq : ‖w r‖ ^ 2 ≤ M0 ^ 2 * r ^ 2 := by nlinarith [norm_nonneg (w r)]
        have hdiv : (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2 ≤ (n : ℝ) ^ 2 * M0 ^ 2 * r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hr.1]; nlinarith
        nlinarith [hr.2, sq_nonneg ((n : ℝ) * M0)]
    have heq_fn : (fun r => r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) =
        fun r => (r * ‖deriv w r‖ ^ 2 + l ^ 2 * r * ‖w r‖ ^ 2) + (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2 := by
      ext r; ring
    rw [heq_fn]
    exact h1.add h2
  have hint_rhs : IntegrableOn (fun r => -(r * (conj (w r) * f r).re)) (Set.Ioo (0 : ℝ) 1) := by
    refine contOn_intOn_Ioo ?_
    have hc1 : ContinuousOn w (Set.Icc 0 1) := hw.continuous.continuousOn
    exact (ContinuousOn.mul continuousOn_id
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hc1).mul hf_cont))).neg
  -- FTC identity on `[ε, 1]` for any `0 < ε < 1`:
  -- `(1/2) ∫_ε^1 en ≤ ∫_ε^1 (-r Re(conj w f)) + |H ε|`
  have hε_ibp : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 / 2 : ℝ) * (∫ r in ε..1, r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) ≤
        (∫ r in ε..1, -(r * (conj (w r) * f r).re)) +
        (ε * (M0 * ε) * M0 + (M0 * ε) ^ 2) := by
    intro ε hε hε1
    let H : ℝ → ℝ := fun r =>
      r * (conj (w r) * deriv w r).re - (r ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) * ‖w r‖ ^ 2
    let dH : ℝ → ℝ := fun r =>
      r * (conj (w r) * radDop n l w r).re +
        (r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2 -
          (2 * r * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2) * ‖w r‖ ^ 2)
    have hH_deriv : ∀ r ∈ Set.uIcc ε 1, HasDerivAt H (dH r) r := by
      intro r hr
      rw [Set.uIcc_of_le hε1.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
      have hden_pos : 0 < (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 := by positivity
      have hconj_d : HasDerivAt (fun t => conj (w t)) (conj (deriv w r)) r :=
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hw_d1 r))
      have hprod_c : HasDerivAt (fun t => conj (w t) * deriv w t)
          (conj (deriv w r) * deriv w r + conj (w r) * deriv (deriv w) r) r :=
        hconj_d.mul (hw_d2 r)
      have hre_d : HasDerivAt (fun t => (conj (w t) * deriv w t).re)
          ((conj (deriv w r) * deriv w r + conj (w r) * deriv (deriv w) r).re) r :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hprod_c
      have hterm1 : HasDerivAt (fun t => t * (conj (w t) * deriv w t).re)
          (1 * (conj (w r) * deriv w r).re +
            r * (conj (deriv w r) * deriv w r + conj (w r) * deriv (deriv w) r).re) r :=
        (hasDerivAt_id r).mul hre_d
      have hnum_d : HasDerivAt (fun t : ℝ => t ^ 2 * l ^ 2) (2 * r * l ^ 2) r := by
        simpa [mul_comm, mul_assoc] using ((hasDerivAt_pow 2 r).mul_const (l ^ 2))
      have hden_d : HasDerivAt (fun t : ℝ => (n : ℝ) ^ 2 + t ^ 2 * l ^ 2) (2 * r * l ^ 2) r := by
        convert (hasDerivAt_const r ((n : ℝ) ^ 2)).add hnum_d using 1; ring
      have hfrac_d : HasDerivAt (fun t : ℝ => t ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + t ^ 2 * l ^ 2))
          (2 * r * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2) r := by
        convert hnum_d.div hden_d hden_pos.ne' using 1
        ring
      have hnorm_d : HasDerivAt (fun t => ‖w t‖ ^ 2) (2 * (conj (w r) * deriv w r).re) r := by
        convert (hw_d1 r).norm_sq using 1
        simp [Complex.inner, mul_comm]
      have hterm2 := hfrac_d.mul hnorm_d
      convert hterm1.sub hterm2 using 1
      have hconj_w : (conj (w r) * w r).re = ‖w r‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hconj_dw : (conj (deriv w r) * deriv w r).re = ‖deriv w r‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hreal_a : ((2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2))) =
          (((2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
      have hreal_pot : ((n : ℂ) ^ 2 / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) =
          ((((n : ℝ) ^ 2 / r ^ 2 + l ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      have hreal_inv : (1 / (r : ℂ)) = (((1 / r : ℝ) : ℂ)) := by push_cast; rfl
      dsimp only [dH, radDop]
      rw [hreal_a, hreal_pot, hreal_inv]
      simp only [mul_sub, sub_mul, mul_add, add_mul, Complex.add_re, Complex.sub_re]
      have h1 : (conj (w r) * (((1 / r : ℝ) : ℂ) * deriv w r)).re = (1 / r) * (conj (w r) * deriv w r).re := by
        rw [← mul_assoc, mul_comm (conj (w r)), mul_assoc, Complex.re_ofReal_mul]
      have h2 : (conj (w r) * ((((2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) * deriv w r)).re =
          (2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) * (conj (w r) * deriv w r).re := by
        rw [← mul_assoc, mul_comm (conj (w r)), mul_assoc, Complex.re_ofReal_mul]
      have h3 : (conj (w r) * (((((n : ℝ) ^ 2 / r ^ 2 + l ^ 2) : ℝ) : ℂ) * w r)).re =
          ((n : ℝ) ^ 2 / r ^ 2 + l ^ 2) * ‖w r‖ ^ 2 := by
        rw [← mul_assoc, mul_comm (conj (w r)), mul_assoc, Complex.re_ofReal_mul, hconj_w]
      rw [hconj_dw, h1, h2, h3]
      field_simp [hr_pos.ne', hden_pos.ne']
      ring
    have hdH_cont : ContinuousOn dH (Set.uIcc ε 1) := by
      rw [Set.uIcc_of_le hε1.le]
      have hc1 : Continuous w := hw.continuous
      have hc2 : Continuous (deriv w) := hw'.continuous
      have hc3 : Continuous (deriv (deriv w)) := (contDiff_infty_iff_deriv.mp hw').2.continuous
      have hr_ne : ∀ r ∈ Set.Icc ε 1, r ≠ 0 := fun r hr => (lt_of_lt_of_le hε hr.1).ne'
      have hrC_ne : ∀ r ∈ Set.Icc ε 1, (r : ℂ) ≠ 0 := fun r hr => Complex.ofReal_ne_zero.mpr (hr_ne r hr)
      have hN_ne : ∀ r ∈ Set.Icc ε 1, ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ≠ 0 := fun r _ => by positivity
      have hNC_ne : ∀ r ∈ Set.Icc ε 1, ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) ≠ 0 := fun r hr => by
        rw [show ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) = (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (hN_ne r hr)
      dsimp only [dH, radDop]
      refine ContinuousOn.add ?_ ?_
      · refine ContinuousOn.mul continuousOn_id (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn hc1.continuousOn).mul ?_))
        refine ContinuousOn.sub (ContinuousOn.add hc3.continuousOn (ContinuousOn.mul ?_ hc2.continuousOn)) ?_
        · exact ContinuousOn.sub (ContinuousOn.div continuousOn_const Complex.continuous_ofReal.continuousOn hrC_ne)
            (ContinuousOn.div (by fun_prop) (by fun_prop) hNC_ne)
        · exact ContinuousOn.mul (ContinuousOn.add (ContinuousOn.div continuousOn_const (by fun_prop)
            (fun r hr => pow_ne_zero 2 (hrC_ne r hr))) continuousOn_const) hc1.continuousOn
      · refine ContinuousOn.sub (ContinuousOn.add (by fun_prop) (ContinuousOn.mul
          (ContinuousOn.add (ContinuousOn.div continuousOn_const continuousOn_id hr_ne) (by fun_prop))
          (by fun_prop))) (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
            (fun r hr => pow_ne_zero 2 (hN_ne r hr))) (by fun_prop))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hdH_cont.intervalIntegrable
    have hH1 : H 1 = 0 := by simp [H, hw1]
    rw [hH1, zero_sub] at hFTC
    have hpt : ∀ r ∈ Set.Ioo ε 1,
        (1 / 2 : ℝ) * (r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) ≤
          dH r - r * (conj (w r) * f r).re := by
      intro r hr
      have hr0 : 0 < r := lt_trans hε hr.1
      have hcw := coercivity_weight_le_half n l r hn
      have hwt : (2 * r * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2) * ‖w r‖ ^ 2 ≤
          (1 / 2 : ℝ) * (((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) := by
        have h1 : 2 * r * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2 =
            (2 * r ^ 2 * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2) / r := by
          field_simp [hr0.ne']
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; nlinarith
        have h2 : (1 / 2 : ℝ) / r ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / r + l ^ 2 * r) := by
          have hdiv_eq : (1 / 2 : ℝ) / r = (1 / 2 : ℝ) * (1 / r) := by ring
          have : 1 / r ≤ (n : ℝ) ^ 2 / r := div_le_div_of_nonneg_right hn1 hr0.le
          have : 0 ≤ l ^ 2 * r := by positivity
          linarith
        have h3 : 2 * r * l ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ^ 2 ≤
            (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / r + l ^ 2 * r) := by
          rw [h1]; exact le_trans (div_le_div_of_nonneg_right hcw hr0.le) h2
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      dsimp only [dH]
      rw [heq r ⟨hr0, hr.2⟩]
      linarith [mul_nonneg hr0.le (sq_nonneg ‖deriv w r‖)]
    have hint_en_ε : IntervalIntegrable (fun r => (1 / 2 : ℝ) * (r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2)) volume ε 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε1.le).mpr
        (hint_en.mono_set (Set.Ioo_subset_Ioo_left hε.le))).const_mul _
    have hint_f_ε : IntervalIntegrable (fun r => r * (conj (w r) * f r).re) volume ε 1 := by
      have hneg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hε1.le).mpr
        (hint_rhs.mono_set (Set.Ioo_subset_Ioo_left hε.le))
      convert hneg.neg using 1
      ext r; simp
    have hmono : (∫ r in ε..1, (1 / 2 : ℝ) * (r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2)) ≤
        ∫ r in ε..1, (dH r - r * (conj (w r) * f r).re) := by
      rw [intervalIntegral.integral_of_le hε1.le, intervalIntegral.integral_of_le hε1.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε1.le).mp hint_en_ε)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε1.le).mp (hdH_cont.intervalIntegrable.sub hint_f_ε))
        measurableSet_Ioo hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hdH_cont.intervalIntegrable hint_f_ε,
        hFTC, sub_eq_add_neg, ← intervalIntegral.integral_neg] at hmono
    -- Bound `-H ε ≤ ε * (M0 * ε) * M0 + (M0 * ε)²`
    have hHε : -H ε ≤ ε * (M0 * ε) * M0 + (M0 * ε) ^ 2 := by
      dsimp only [H]
      have h1 : -(ε * (conj (w ε) * deriv w ε).re) ≤ ε * (M0 * ε) * M0 := by
        have hre : |(conj (w ε) * deriv w ε).re| ≤ ‖w ε‖ * ‖deriv w ε‖ := by
          calc |(conj (w ε) * deriv w ε).re| ≤ ‖conj (w ε) * deriv w ε‖ := Complex.abs_re_le_norm _
            _ = ‖w ε‖ * ‖deriv w ε‖ := by rw [norm_mul, RCLike.norm_conj]
        have hwε := hMVT0 ε ⟨hε.le, hε1.le⟩
        have hdwε := hM0 ε ⟨hε.le, hε1.le⟩
        have hprod : ‖w ε‖ * ‖deriv w ε‖ ≤ (M0 * ε) * M0 :=
          mul_le_mul hwε hdwε (norm_nonneg _) (mul_nonneg hM0_nn hε.le)
        have hle := neg_le_abs ((conj (w ε) * deriv w ε).re)
        nlinarith
      have h2 : (ε ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + ε ^ 2 * l ^ 2)) * ‖w ε‖ ^ 2 ≤ (M0 * ε) ^ 2 := by
        have hfrac : ε ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + ε ^ 2 * l ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [sq_nonneg (n : ℝ)]
        have hwε := hMVT0 ε ⟨hε.le, hε1.le⟩
        have hsq : ‖w ε‖ ^ 2 ≤ (M0 * ε) ^ 2 := by nlinarith [norm_nonneg (w ε)]
        have hnn : 0 ≤ ε ^ 2 * l ^ 2 / ((n : ℝ) ^ 2 + ε ^ 2 * l ^ 2) := by positivity
        nlinarith
      linarith
    linarith
  -- Pass `ε → 0⁺` by splitting `(0, 1) = (0, ε] ∪ (ε, 1)` on bounded integrands!
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf 0 ⟨le_rfl, zero_le_one⟩)
  by_contra hgt
  push Not at hgt
  set gap := (1 / 2 : ℝ) * (∫ r in Set.Ioo (0 : ℝ) 1,
      r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) -
    ∫ r in Set.Ioo (0 : ℝ) 1, -(r * (conj (w r) * f r).re)
  have hgap : 0 < gap := sub_pos.mpr hgt
  let B : ℝ := M0 ^ 2 + (n : ℝ) ^ 2 * M0 ^ 2 + l ^ 2 * M0 ^ 2 + M0 * Mf + 2 * M0 ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  let ε : ℝ := min (1 / 2) (gap / (4 * B))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hibp := hε_ibp ε hε_pos hε1
  -- Split LHS `(0, 1) = (0, ε] ∪ (ε, 1)`
  have hsplit_en : (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) =
      (∫ r in Set.Ioc (0 : ℝ) ε, r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) +
      (∫ r in ε..1, r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hε1.le, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hU : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) ε ∪ Set.Ioc ε 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hε_pos.le hε1.le).symm
    have hint_Ioc := (integrableOn_Ioo_iff_integrableOn_Ioc).mp hint_en
    rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right hε1.le))
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left hε_pos.le))]
  have hsplit_rhs : (∫ r in Set.Ioo (0 : ℝ) 1, -(r * (conj (w r) * f r).re)) =
      (∫ r in Set.Ioc (0 : ℝ) ε, -(r * (conj (w r) * f r).re)) +
      (∫ r in ε..1, -(r * (conj (w r) * f r).re)) := by
    rw [intervalIntegral.integral_of_le hε1.le, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hU : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) ε ∪ Set.Ioc ε 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hε_pos.le hε1.le).symm
    have hint_Ioc := (integrableOn_Ioo_iff_integrableOn_Ioc).mp hint_rhs
    rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right hε1.le))
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left hε_pos.le))]
  have htail_en : (∫ r in Set.Ioc (0 : ℝ) ε, r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) ≤
      (M0 ^ 2 + (n : ℝ) ^ 2 * M0 ^ 2 + l ^ 2 * M0 ^ 2) * ε := by
    have hmono : (∫ r in Set.Ioc (0 : ℝ) ε, r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) ≤
        ∫ _ in Set.Ioc (0 : ℝ) ε, (M0 ^ 2 + (n : ℝ) ^ 2 * M0 ^ 2 + l ^ 2 * M0 ^ 2) := by
      refine setIntegral_mono_on
        (((integrableOn_Ioo_iff_integrableOn_Ioc).mp hint_en).mono_set (Set.Ioc_subset_Ioc_right hε1.le))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc ?_
      intro r hr
      have hr1 : r ≤ 1 := le_trans hr.2 hε1.le
      have hdw := hM0 r ⟨hr.1.le, hr1⟩
      have hw_r := hMVT0 r ⟨hr.1.le, hr1⟩
      have h1 : r * ‖deriv w r‖ ^ 2 ≤ M0 ^ 2 := by nlinarith [norm_nonneg (deriv w r)]
      have h2 : (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2 ≤ (n : ℝ) ^ 2 * M0 ^ 2 := by
        have hsq : ‖w r‖ ^ 2 ≤ M0 ^ 2 * r ^ 2 := by nlinarith [norm_nonneg (w r)]
        have : (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2 ≤ (n : ℝ) ^ 2 * M0 ^ 2 * r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hr.1]; nlinarith
        nlinarith [sq_nonneg ((n : ℝ) * M0)]
      have h3 : l ^ 2 * r * ‖w r‖ ^ 2 ≤ l ^ 2 * M0 ^ 2 := by
        have hw_le : ‖w r‖ ≤ M0 := by nlinarith [hw_r, hr1, hM0_nn]
        have hsq : ‖w r‖ ^ 2 ≤ M0 ^ 2 := by nlinarith [norm_nonneg (w r)]
        have hr_sq : r * ‖w r‖ ^ 2 ≤ M0 ^ 2 := by nlinarith [hr.1, hr1, sq_nonneg ‖w r‖]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr_sq (sq_nonneg l)
      linarith
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hε_pos.le, sub_zero, mul_comm] at hmono
    exact hmono
  have htail_rhs : -(∫ r in Set.Ioc (0 : ℝ) ε, -(r * (conj (w r) * f r).re)) ≤ (M0 * Mf) * ε := by
    rw [← integral_neg]
    have hmono : (∫ r in Set.Ioc (0 : ℝ) ε, -(-(r * (conj (w r) * f r).re))) ≤ ∫ _ in Set.Ioc (0 : ℝ) ε, M0 * Mf := by
      refine setIntegral_mono_on
        ((((integrableOn_Ioo_iff_integrableOn_Ioc).mp hint_rhs).mono_set (Set.Ioc_subset_Ioc_right hε1.le)).neg)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc ?_
      intro r hr
      simp only [neg_neg]
      have hr1 : r ≤ 1 := le_trans hr.2 hε1.le
      have hre : (conj (w r) * f r).re ≤ ‖w r‖ * ‖f r‖ := by
        calc (conj (w r) * f r).re ≤ ‖conj (w r) * f r‖ := Complex.re_le_norm _
          _ = ‖w r‖ * ‖f r‖ := by rw [norm_mul, RCLike.norm_conj]
      have hw_r : ‖w r‖ ≤ M0 := by nlinarith [hMVT0 r ⟨hr.1.le, hr1⟩]
      have hf_r := hMf r ⟨hr.1.le, hr1⟩
      have hprod : ‖w r‖ * ‖f r‖ ≤ M0 * Mf := mul_le_mul hw_r hf_r (norm_nonneg _) hM0_nn
      nlinarith [hr.1, hr1, mul_nonneg hM0_nn hMf_nn]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hε_pos.le, sub_zero, mul_comm] at hmono
    exact hmono
  have hbd_ε : ε * (M0 * ε) * M0 + (M0 * ε) ^ 2 ≤ 2 * M0 ^ 2 * ε := by
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [sq_nonneg M0]
  have hBε : B * ε < gap := by
    have hε_le : ε ≤ gap / (4 * B) := min_le_right _ _
    have h1 : B * ε ≤ B * (gap / (4 * B)) := mul_le_mul_of_nonneg_left hε_le hB_pos.le
    have h2 : B * (gap / (4 * B)) = gap / 4 := by field_simp [hB_pos.ne']
    linarith
  dsimp only [B, gap] at hBε
  have hnn_c : 0 ≤ (M0 ^ 2 + (n : ℝ) ^ 2 * M0 ^ 2 + l ^ 2 * M0 ^ 2) * ε := by positivity
  linarith [hibp, hsplit_en, hsplit_rhs, htail_en, htail_rhs, hbd_ε, hBε, hnn_c, hε_pos]

/-! ## 3. Lemma 4.2: Wall Profile Decay and Cancellation Bound -/

/-- Cauchy--Schwarz on `Ioo 0 1` with weight `r`:
    `∫₀¹ -(r * (conj w * f).re) ≤ (∫₀¹ r ‖w‖² * g²)^{1/2} * (∫₀¹ r ‖f‖² / g²)^{1/2}`
    (used with `g = 1/(1 - r)` for `Wa` and `g = 1` for `χ Wa`). -/
lemma weighted_cs_Ioo {p q : ℝ → ℝ}
    (hp : IntegrableOn p (Set.Ioo (0 : ℝ) 1)) (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1))
    (hp_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ p r) (hq_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q r)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioo (0 : ℝ) 1))
    (hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 1, h r ≤ Real.sqrt (p r) * Real.sqrt (q r)) :
    (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤
      Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, p r) * Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, q r) := by
  let P := ∫ r in Set.Ioo (0 : ℝ) 1, p r
  let Q := ∫ r in Set.Ioo (0 : ℝ) 1, q r
  have hP_nn : 0 ≤ P := setIntegral_nonneg measurableSet_Ioo hp_nn
  have hQ_nn : 0 ≤ Q := setIntegral_nonneg measurableSet_Ioo hq_nn
  by_cases hP0 : P = 0
  · -- For every `t > 0`, `h r ≤ (1/(2t)) p r + (t/2) q r`, so `∫ h ≤ (t/2) Q` for all `t > 0`, hence `∫ h ≤ 0`
    have hle0 : (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ 0 := by
      by_contra hpos; push Not at hpos
      let t : ℝ := (∫ r in Set.Ioo (0 : ℝ) 1, h r) / (Q + 1)
      have ht : 0 < t := div_pos hpos (by linarith)
      have hmono : (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ ∫ r in Set.Ioo (0 : ℝ) 1, ((1 / (2 * t)) * p r + (t / 2) * q r) := by
        refine setIntegral_mono_on hh ((hp.const_mul _).add (hq.const_mul _)) measurableSet_Ioo ?_
        intro r hr
        have hAM : Real.sqrt (p r) * Real.sqrt (q r) ≤ (1 / (2 * t)) * p r + (t / 2) * q r := by
          have hsq : 0 ≤ (Real.sqrt (p r) / Real.sqrt t - Real.sqrt t * Real.sqrt (q r)) ^ 2 := sq_nonneg _
          have hrt_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
          have hrt_p : Real.sqrt (p r) ^ 2 = p r := Real.sq_sqrt (hp_nn r hr)
          have hrt_q : Real.sqrt (q r) ^ 2 = q r := Real.sq_sqrt (hq_nn r hr)
          have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
          have hexp : (Real.sqrt (p r) / Real.sqrt t - Real.sqrt t * Real.sqrt (q r)) ^ 2 =
              p r / t - 2 * (Real.sqrt (p r) * Real.sqrt (q r)) + t * q r := by
            rw [sub_sq, div_pow, mul_pow, hrt_t, hrt_p, hrt_q]
            field_simp [hrt_pos.ne']
          have h1 : (1 / (2 * t)) * p r = p r / t / 2 := by ring
          linarith
        exact le_trans (hpt r hr) hAM
      rw [integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul] at hmono
      change (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ (1 / (2 * t)) * P + (t / 2) * Q at hmono
      rw [hP0, mul_zero, zero_add] at hmono
      have htQ : (t / 2) * Q < ∫ r in Set.Ioo (0 : ℝ) 1, h r := by
        dsimp only [t]
        rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < (Q + 1) * 2)]
        nlinarith
      linarith
    change _ ≤ Real.sqrt P * Real.sqrt Q
    rw [hP0, Real.sqrt_zero, zero_mul]; exact hle0
  · by_cases hQ0 : Q = 0
    · have hle0 : (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ 0 := by
        by_contra hpos; push Not at hpos
        let t : ℝ := (∫ r in Set.Ioo (0 : ℝ) 1, h r) / (P + 1)
        have ht : 0 < t := div_pos hpos (by linarith)
        have hmono : (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ ∫ r in Set.Ioo (0 : ℝ) 1, ((t / 2) * p r + (1 / (2 * t)) * q r) := by
          refine setIntegral_mono_on hh ((hp.const_mul _).add (hq.const_mul _)) measurableSet_Ioo ?_
          intro r hr
          have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (p r) - Real.sqrt (q r) / Real.sqrt t) ^ 2 := sq_nonneg _
          have hrt_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
          have hrt_p : Real.sqrt (p r) ^ 2 = p r := Real.sq_sqrt (hp_nn r hr)
          have hrt_q : Real.sqrt (q r) ^ 2 = q r := Real.sq_sqrt (hq_nn r hr)
          have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
          have hexp : (Real.sqrt t * Real.sqrt (p r) - Real.sqrt (q r) / Real.sqrt t) ^ 2 =
              t * p r - 2 * (Real.sqrt (p r) * Real.sqrt (q r)) + q r / t := by
            rw [sub_sq, div_pow, mul_pow, hrt_t, hrt_p, hrt_q]
            field_simp [hrt_pos.ne']
          have h1 : (1 / (2 * t)) * q r = q r / t / 2 := by ring
          linarith [hpt r hr]
        rw [integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul] at hmono
        change (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ (t / 2) * P + (1 / (2 * t)) * Q at hmono
        rw [hQ0, mul_zero, add_zero] at hmono
        have htP : (t / 2) * P < ∫ r in Set.Ioo (0 : ℝ) 1, h r := by
          dsimp only [t]
          rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < (P + 1) * 2)]
          nlinarith
        linarith
      change _ ≤ Real.sqrt P * Real.sqrt Q
      rw [hQ0, Real.sqrt_zero, mul_zero]; exact hle0
    · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
      have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
      let t : ℝ := Real.sqrt (P / Q)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hP_pos hQ_pos)
      have hmono : (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ ∫ r in Set.Ioo (0 : ℝ) 1, ((1 / (2 * t)) * p r + (t / 2) * q r) := by
        refine setIntegral_mono_on hh ((hp.const_mul _).add (hq.const_mul _)) measurableSet_Ioo ?_
        intro r hr
        have hsq : 0 ≤ (Real.sqrt (p r) / Real.sqrt t - Real.sqrt t * Real.sqrt (q r)) ^ 2 := sq_nonneg _
        have hrt_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hrt_p : Real.sqrt (p r) ^ 2 = p r := Real.sq_sqrt (hp_nn r hr)
        have hrt_q : Real.sqrt (q r) ^ 2 = q r := Real.sq_sqrt (hq_nn r hr)
        have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
        have hexp : (Real.sqrt (p r) / Real.sqrt t - Real.sqrt t * Real.sqrt (q r)) ^ 2 =
            p r / t - 2 * (Real.sqrt (p r) * Real.sqrt (q r)) + t * q r := by
          rw [sub_sq, div_pow, mul_pow, hrt_t, hrt_p, hrt_q]
          field_simp [hrt_pos.ne']
        have h1 : (1 / (2 * t)) * p r = p r / t / 2 := by ring
        linarith [hpt r hr]
      rw [integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul] at hmono
      change (∫ r in Set.Ioo (0 : ℝ) 1, h r) ≤ (1 / (2 * t)) * P + (t / 2) * Q at hmono
      have heval : (1 / (2 * t)) * P + (t / 2) * Q = Real.sqrt P * Real.sqrt Q := by
        dsimp only [t]
        rw [Real.sqrt_div hP_pos.le]
        have hrtP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
        have hrtQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
        field_simp [hrtP.ne', hrtQ.ne']
        rw [Real.sq_sqrt hP_pos.le, Real.sq_sqrt hQ_pos.le]
        ring
      linarith

private lemma radEm_integrable {n : ℕ} {l : ℝ} {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hw0 : w 0 = 0) :
    IntegrableOn (fun r => r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2)
      (Set.Ioo (0 : ℝ) 1) := by
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw'.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have h1 : IntegrableOn (fun r => r * ‖deriv w r‖ ^ 2 + l ^ 2 * r * ‖w r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    cont_intOn_Ioo ((continuous_id.mul (hw'.continuous.norm.pow 2)).add
      ((continuous_const.mul continuous_id).mul (hw.continuous.norm.pow 2)))
  have h2 : IntegrableOn (fun r => (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (n : ℝ) ^ 2 * M0 ^ 2)) ?_ ?_
    · exact ((ContinuousOn.div continuousOn_const continuousOn_id
          fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) => hr.1.ne').mul
        (hw.continuous.norm.pow 2).continuousOn).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr_pos : 0 < r := hr.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := w) (f' := deriv w) (s := Set.Icc (0 : ℝ) 1) (C := M0)
        (fun x _ => (hw.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).hasDerivAt.hasDerivWithinAt)
        (fun x hx => hM0 x hx) (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self hr)
      rw [hw0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1.le] at hMVT
      have hsq : ‖w r‖ ^ 2 ≤ M0 ^ 2 * r ^ 2 := by nlinarith [norm_nonneg (w r)]
      have hdiv : (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2 ≤ (n : ℝ) ^ 2 * M0 ^ 2 * r := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr.1]; nlinarith
      nlinarith [hr.2, sq_nonneg ((n : ℝ) * M0)]
  have heq_fn : (fun r => r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) =
      fun r => (r * ‖deriv w r‖ ^ 2 + l ^ 2 * r * ‖w r‖ ^ 2) + (n : ℝ) ^ 2 / r * ‖w r‖ ^ 2 := by
    ext r; ring
  rw [heq_fn]; exact h1.add h2

set_option maxHeartbeats 800000 in
/-- **Lemma 4.2 (`walldecay`)**:
    For the common wall profile `W_a` (`𝒟 W_a = U_a`, `W_a(0) = W_a(1) = 0`) satisfying (4.3),
    we prove BOTH inequalities of eq. (4.4):
    `m * radL2 W_a + radL2 (deriv W_a) ≤ C₁ * A^{-3/2}` and
    `radL2 (a * deriv W_a) ≤ C₂ * min 1 (l² / n²) * A^{-3/2}`! -/
theorem lemma_4_2_walldecay
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (n : ℕ) (l A : ℝ) (Wa Ua : ℝ → ℂ),
        1 ≤ n → 0 < l → 0 < A →
        ContDiff ℝ ∞ Wa → ContDiff ℝ ∞ Ua → Wa 0 = 0 → Wa 1 = 0 →
        (∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
          ∫ r in Set.Ioo (0 : ℝ) ρ, r * ‖Ua r‖ ^ 2 ≤ C * A⁻¹ * Real.exp (-c * (1 - ρ) * A)) →
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, radDop n l Wa r = Ua r) →
        ((n : ℝ) + l) * radL2 Wa + radL2 (deriv Wa) ≤ C1 * A ^ (-(3 / 2 : ℝ)) ∧
        radL2 (fun r => (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r) ≤
          C2 * min 1 (l ^ 2 / (n : ℝ) ^ 2) * A ^ (-(3 / 2 : ℝ)) := by
  -- Construct a fixed smooth cutoff `χ : ℝ → ℝ` equal to `1` on `[0, 1/2]` and `0` on `[3/4, 1]`
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let χ : ℝ → ℝ := fun r => b r
  have hχ_sm : ContDiff ℝ ∞ χ := b.contDiff
  have hχ'_sm : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_sm).2
  have hχ''_sm : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ'_sm).2
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hχ'_sm.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hχ''_sm.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hM1_nn : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0 ⟨le_rfl, zero_le_one⟩)
  have hM2_nn : 0 ≤ M2 := le_trans (norm_nonneg _) (hM2 0 ⟨le_rfl, zero_le_one⟩)
  let K_ua : ℝ := Real.sqrt (2 * C / c ^ 2)
  have hKua_pos : 0 < K_ua := Real.sqrt_pos.mpr (by positivity)
  let C_Em : ℝ := 2 * Real.sqrt 12 * K_ua
  have hCEm_pos : 0 < C_Em := by positivity
  let C1 : ℝ := (Real.sqrt 2 + 1) * C_Em
  let C_cut : ℝ := 4 * K_ua + 2 * M1 * C_Em + (M2 + 6 * M1) * Real.sqrt 2 * C_Em
  let C2 : ℝ := max (2 * C_Em) (4 * C_Em + 2 * Real.sqrt 2 * C_cut)
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C1, C2, hC1_pos, hC2_pos, ?_⟩
  intro n l A Wa Ua hn hl hA hWa hUa hWa0 hWa1 h43 hODE
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set m := (n : ℝ) + l
  have hm_pos : 0 < m := by positivity
  have hWa' : ContDiff ℝ ∞ (deriv Wa) := (contDiff_infty_iff_deriv.mp hWa).2
  -- Step 1: Exponential weight bound `∫₀¹ (1 - r)² r ‖Ua r‖² ≤ K_ua² A⁻³`
  have hUa_wt := exp_weight_integral hUa hC hc hA h43
  -- Step 2: Weighted Hardy bound on `(0, 1)` for `Wa`:
  -- `∫₀¹ r ‖Wa r‖² / (1 - r)² ≤ 12 * radEm n l Wa ^ 2`
  have hEm_int : IntegrableOn (fun r => r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2)
      (Set.Ioo (0 : ℝ) 1) := radEm_integrable hWa hWa0
  have hEm_sq_eq : radEm n l Wa ^ 2 = ∫ r in Set.Ioo (0 : ℝ) 1,
      r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun r hr => by have := hr.1; positivity)
  -- Hardy on `(0, 1)`: split `(0, 1) = (0, 1/2] ∪ (1/2, 1)`
  have hHardy_full_int : IntegrableOn (fun r => r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hWa'.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M0 ^ 2)) ?_ ?_
    · have := hWa.continuous
      exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => pow_ne_zero 2 (by linarith [hr.2])).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr_pos : 0 < r := hr.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Wa) (f' := deriv Wa) (s := Set.Icc (0 : ℝ) 1) (C := M0)
        (fun x _ => (hWa.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
        (fun x hx => hM0 x hx) (convex_Icc _ _) (right_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self hr)
      rw [hWa1, sub_zero, Real.norm_eq_abs, abs_of_nonpos (by linarith [hr.2])] at hMVT
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      rw [div_le_iff₀ (sq_pos_of_pos h1r)]
      nlinarith [norm_nonneg (Wa r), hr.1, hr.2]
  have hHardy_full : (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) ≤ 12 * radEm n l Wa ^ 2 := by
    rw [hEm_sq_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hU : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2) 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hint_Ioc := (integrableOn_Ioo_iff_integrableOn_Ioc).mp hHardy_full_int
    rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left (by norm_num)))]
    -- Inner half `(0, 1/2]`: `1 / (1 - r)² ≤ 4` and `r ≤ n² / r`, so `≤ 4 * E_m(Wa)²`
    have hinner : (∫ r in Set.Ioc (0 : ℝ) (1 / 2), r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) ≤
        4 * ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      have hsub : (∫ r in Set.Ioc (0 : ℝ) (1 / 2), r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) ≤
          ∫ r in Set.Ioc (0 : ℝ) (1 / 2), 4 * (r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2) := by
        refine setIntegral_mono_on (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
          ((((integrableOn_Ioo_iff_integrableOn_Ioc).mp hEm_int).mono_set (Set.Ioc_subset_Ioc_right (by norm_num))).const_mul 4)
          measurableSet_Ioc ?_
        intro r hr
        have h1r : 1 / 2 ≤ 1 - r := by linarith [hr.2]
        have h4 : 1 ≤ 4 * (1 - r) ^ 2 := by nlinarith
        have hdiv : r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2 ≤ 4 * (r * ‖Wa r‖ ^ 2) := by
          rw [div_le_iff₀ (by nlinarith)]
          have hnn : 0 ≤ r * ‖Wa r‖ ^ 2 := mul_nonneg hr.1.le (sq_nonneg _)
          nlinarith [h4, hnn]
        have hr_le : r ≤ (n : ℝ) ^ 2 / r := by
          rw [le_div_iff₀ hr.1]
          have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hn1]
          nlinarith [hr.1, hr.2, hn2]
        have hterm : r * ‖Wa r‖ ^ 2 ≤ ((n : ℝ) ^ 2 / r) * ‖Wa r‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hr_le (sq_nonneg _)
        have hnn1 : 0 ≤ r * ‖deriv Wa r‖ ^ 2 := mul_nonneg hr.1.le (sq_nonneg _)
        have hnn2 : 0 ≤ l ^ 2 * r * ‖Wa r‖ ^ 2 := by have := hr.1; positivity
        linarith
      refine le_trans hsub (setIntegral_mono_set
        (((integrableOn_Ioo_iff_integrableOn_Ioc).mp hEm_int).const_mul 4) ?_
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by norm_num))))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have := hr.1; positivity
    -- Outer half `(1/2, 1)`: by `hardy_half_one`, `≤ 8 * ∫_{1/2}^1 r ‖Wa'‖² ≤ 8 * E_m(Wa)²`
    have houter : (∫ r in Set.Ioc (1 / 2 : ℝ) 1, r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) ≤
        8 * ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hH := hardy_half_one hWa hWa1
      have hle : (∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2) ≤
          ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 := by
        have h1 : (∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2) ≤
            ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2 := by
          refine setIntegral_mono_set (cont_intOn_Ioo (by have := hWa'.continuous; fun_prop)) ?_
            (Eventually.of_forall (Set.Ioo_subset_Ioo_left (by norm_num)))
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact mul_nonneg hr.1.le (sq_nonneg _)
        have h2 : (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2) ≤
            ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wa r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 := by
          refine setIntegral_mono_on (cont_intOn_Ioo (by have := hWa'.continuous; fun_prop))
            hEm_int measurableSet_Ioo fun r hr => ?_
          have := hr.1; linarith [show 0 ≤ ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 by positivity]
        exact le_trans h1 h2
      linarith
    linarith
  -- Step 3: Test `𝒟 Wa = Ua` with `Wa` using `coercivity_D_op` + `weighted_cs_Ioo` ⇒ `radEm n l Wa ≤ C_Em * A^{-3/2}`!
  have hEm_bound : radEm n l Wa ≤ C_Em * A ^ (-(3 / 2 : ℝ)) := by
    have hcoerc := coercivity_D_op hn hWa hWa0 hWa1 hUa.continuous.continuousOn hODE
    rw [← hEm_sq_eq] at hcoerc
    have hcs : (∫ r in Set.Ioo (0 : ℝ) 1, -(r * (conj (Wa r) * Ua r).re)) ≤
        Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) *
        Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2)) := by
      refine weighted_cs_Ioo hHardy_full_int
        (cont_intOn_Ioo (by have := hUa.continuous; fun_prop))
        (fun r hr => by have := hr.1; positivity) (fun r hr => by have := hr.1; positivity)
        (cont_intOn_Ioo (by have := hWa.continuous; have := hUa.continuous; fun_prop)) ?_
      intro r hr
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      have hre : -(conj (Wa r) * Ua r).re ≤ ‖Wa r‖ * ‖Ua r‖ := by
        calc -(conj (Wa r) * Ua r).re ≤ |(conj (Wa r) * Ua r).re| := neg_le_abs _
          _ ≤ ‖conj (Wa r) * Ua r‖ := Complex.abs_re_le_norm _
          _ = ‖Wa r‖ * ‖Ua r‖ := by rw [norm_mul, RCLike.norm_conj]
      have hprod : Real.sqrt (r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) * Real.sqrt ((1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2)) =
          r * (‖Wa r‖ * ‖Ua r‖) := by
        rw [← Real.sqrt_mul (by have := hr.1; positivity)]
        have heq : (r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) * ((1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2)) = (r * (‖Wa r‖ * ‖Ua r‖)) ^ 2 := by
          field_simp [h1r.ne']
        rw [heq, Real.sqrt_sq (by have := hr.1; positivity)]
      rw [hprod]
      nlinarith [hr.1]
    have hEm_nn : 0 ≤ radEm n l Wa := Real.sqrt_nonneg _
    have hrt1 : Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2) ≤ Real.sqrt 12 * radEm n l Wa := by
      calc Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖Wa r‖ ^ 2 / (1 - r) ^ 2)
          ≤ Real.sqrt (12 * radEm n l Wa ^ 2) := Real.sqrt_le_sqrt hHardy_full
        _ = Real.sqrt 12 * radEm n l Wa := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hEm_nn]
    have hrt2 : Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2)) ≤ K_ua * A ^ (-(3 / 2 : ℝ)) := by
      have hpow : Real.sqrt (A ^ (-3 : ℝ)) = A ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]; norm_num
      calc Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2))
          ≤ Real.sqrt ((2 * C / c ^ 2) * A ^ (-3 : ℝ)) := Real.sqrt_le_sqrt hUa_wt
        _ = K_ua * A ^ (-(3 / 2 : ℝ)) := by rw [Real.sqrt_mul (by positivity), hpow]
    have hquad : (1 / 2 : ℝ) * radEm n l Wa ^ 2 ≤ (Real.sqrt 12 * radEm n l Wa) * (K_ua * A ^ (-(3 / 2 : ℝ))) :=
      le_trans hcoerc (le_trans hcs (mul_le_mul hrt1 hrt2 (Real.sqrt_nonneg _) (by positivity)))
    by_cases hEm0 : radEm n l Wa = 0
    · rw [hEm0]; positivity
    · have hEm_pos : 0 < radEm n l Wa := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hEm0)
      dsimp only [C_Em]; nlinarith
  -- Step 4: Deduce `m * radL2 Wa + radL2 (deriv Wa) ≤ C1 * A^{-3/2}` from `radEm n l Wa`!
  have hm_radL2 : ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → w 0 = 0 → m * radL2 w ≤ Real.sqrt 2 * radEm n l w := by
    intro w hw hw0
    have hEm_w_int : IntegrableOn (fun r => r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1) := radEm_integrable hw hw0
    have hsq_le : m ^ 2 * radL2Sq w ≤ 2 * (∫ r in Set.Ioo (0 : ℝ) 1,
        r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) := by
      unfold radL2Sq
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (cont_intOn_Ioo (by have := hw.continuous; fun_prop))
        (hEm_w_int.const_mul 2) measurableSet_Ioo fun r hr => ?_
      have hm2 : m ^ 2 ≤ 2 * ((n : ℝ) ^ 2 + l ^ 2) := by dsimp only [m]; nlinarith [sq_nonneg ((n : ℝ) - l)]
      have hr_le : (n : ℝ) ^ 2 * r ≤ (n : ℝ) ^ 2 / r := by
        rw [le_div_iff₀ hr.1]
        have hrr : r * r ≤ 1 := by nlinarith [hr.1, hr.2]
        nlinarith [hrr, sq_nonneg (n : ℝ)]
      have h1 : m ^ 2 * (r * ‖w r‖ ^ 2) ≤ 2 * (((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2) := by
        have h2 : m ^ 2 * r ≤ 2 * ((n : ℝ) ^ 2 / r + l ^ 2 * r) := by
          have hm2r : m ^ 2 * r ≤ 2 * ((n : ℝ) ^ 2 + l ^ 2) * r := mul_le_mul_of_nonneg_right hm2 hr.1.le
          linarith [hr_le]
        have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w r‖)
        linarith
      linarith [mul_nonneg hr.1.le (sq_nonneg ‖deriv w r‖)]
    unfold radL2 radEm
    rw [← Real.sqrt_sq hm_pos.le, ← Real.sqrt_mul (sq_nonneg m), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hsq_le
  have hderiv_radL2 : radL2 (deriv Wa) ≤ radEm n l Wa := by
    unfold radL2 radL2Sq radEm
    refine Real.sqrt_le_sqrt (setIntegral_mono_on (cont_intOn_Ioo (by have := hWa'.continuous; fun_prop))
      hEm_int measurableSet_Ioo fun r hr => ?_)
    have := hr.1; linarith [show 0 ≤ ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖Wa r‖ ^ 2 by positivity]
  have hFirst : m * radL2 Wa + radL2 (deriv Wa) ≤ C1 * A ^ (-(3 / 2 : ℝ)) := by
    have h1 := hm_radL2 Wa hWa hWa0
    dsimp only [C1]; nlinarith [hEm_bound, hderiv_radL2]
  refine ⟨hFirst, ?_⟩
  -- Step 5: Bound `radL2 (a * deriv Wa) ≤ C2 * min 1 (l² / n²) * A^{-3/2}`!
  by_cases hln : l ≤ (n : ℝ)
  · -- Case `l ≤ n`: `min 1 (l²/n²) = l²/n²`, and `a(r) ≤ 2 l²/n²` everywhere on `(0, 1)`!
    have hmin_eq : min 1 (l ^ 2 / (n : ℝ) ^ 2) = l ^ 2 / (n : ℝ) ^ 2 :=
      min_eq_right ((div_le_one (sq_pos_of_pos hn_pos)).mpr (by nlinarith))
    rw [hmin_eq]
    have ha_le : radL2 (fun r => (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r) ≤
        (2 * l ^ 2 / (n : ℝ) ^ 2) * radL2 (deriv Wa) := by
      unfold radL2 radL2Sq
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * l ^ 2 / (n : ℝ) ^ 2),
          ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
      refine Real.sqrt_le_sqrt (setIntegral_mono_on ?_
        (cont_intOn_Ioo (by have := hWa'.continuous; fun_prop)) measurableSet_Ioo fun r hr => ?_)
      · refine contOn_intOn_Ioo ?_
        have := hWa'.continuous
        refine ContinuousOn.mul continuousOn_id (ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.mul ?_ this.continuousOn)) 2)
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r _ => ?_
        rw [show ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) = (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      · have hnorm_a : ‖2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)‖ =
            2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by
          rw [show 2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) =
            (((2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hr.1; positivity)]
        rw [norm_mul, mul_pow, hnorm_a]
        have hab := (coeff_a_bounds hn hl.le hr.1.le).1 hr.2.le
        have hsq : (2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) ^ 2 ≤ (2 * l ^ 2 / (n : ℝ) ^ 2) ^ 2 := by
          nlinarith [show 0 ≤ 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) by have := hr.1; positivity]
        nlinarith [mul_nonneg hr.1.le (sq_nonneg ‖deriv Wa r‖)]
    have hC2_ge : 2 * C_Em ≤ C2 := le_max_left _ _
    have h1 : (2 * l ^ 2 / (n : ℝ) ^ 2) * radL2 (deriv Wa) ≤ (2 * C_Em) * (l ^ 2 / (n : ℝ) ^ 2) * A ^ (-(3 / 2 : ℝ)) := by
      have h2 := le_trans hderiv_radL2 hEm_bound
      have : 0 ≤ l ^ 2 / (n : ℝ) ^ 2 := by positivity
      calc (2 * l ^ 2 / (n : ℝ) ^ 2) * radL2 (deriv Wa)
          = 2 * (l ^ 2 / (n : ℝ) ^ 2) * radL2 (deriv Wa) := by ring
        _ ≤ 2 * (l ^ 2 / (n : ℝ) ^ 2) * (C_Em * A ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * C_Em) * (l ^ 2 / (n : ℝ) ^ 2) * A ^ (-(3 / 2 : ℝ)) := by ring
    exact le_trans ha_le (le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2_ge (by positivity)) (by positivity)))
  · -- Case `l > n`: `min 1 (l²/n²) = 1`; split `(0, 1) = (0, 1/2] ∪ (1/2, 1)` and apply `coercivity_D_op` to `χ * Wa`!
    push Not at hln
    have hmin_eq : min 1 (l ^ 2 / (n : ℝ) ^ 2) = 1 :=
      min_eq_left ((one_le_div (sq_pos_of_pos hn_pos)).mpr (by nlinarith))
    rw [hmin_eq, mul_one]
    -- Define `w_cut r = (χ r : ℂ) * Wa r`, which is `ContDiff ℝ ∞`, vanishes at `0` and `1`, and equals `Wa` on `[0, 1/2]`!
    let w_cut : ℝ → ℂ := fun r => (χ r : ℂ) * Wa r
    have hw_cut_sm : ContDiff ℝ ∞ w_cut := (Complex.ofRealCLM.contDiff.comp hχ_sm).mul hWa
    have hw_cut_0 : w_cut 0 = 0 := by simp [w_cut, hWa0]
    have hw_cut_1 : w_cut 1 = 0 := by simp [w_cut, hWa1]
    have hχ_supp_0 : ∀ r : ℝ, 3 / 4 ≤ r → χ r = 0 := fun r hr =>
      b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact hr)
    have hχ_one : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), χ r = 1 := fun r hr =>
      b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hr.2)
    have hχ'_zero_inner : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv χ r = 0 := by
      intro r hr
      have hev : χ =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        exact hχ_one s (Set.Ioo_subset_Icc_self hs)
      rw [hev.deriv_eq, deriv_const]
    have hχ'_zero_outer : ∀ r : ℝ, 3 / 4 < r → deriv χ r = 0 := by
      intro r hr
      have hev : χ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact hχ_supp_0 s hs.le
      rw [hev.deriv_eq, deriv_const]
    -- Product rule for `𝒟(χ * Wa)` on `(0, 1)`:
    -- `𝒟(χ Wa) = χ Ua + 2 χ' Wa' + (χ'' + (1/r - a) χ') Wa`
    -- Since `deriv χ r = 0` on `[0, 1/2)`, we replace `1/r` by `1 / max r (1/4)` so `f_cut'` is continuous on `[0, 1]`!
    let f_cut' : ℝ → ℂ := fun r =>
      (χ r : ℂ) * Ua r + 2 * ((deriv χ r : ℝ) : ℂ) * deriv Wa r +
      (((deriv (deriv χ) r : ℝ) : ℂ) +
        (((1 / max r (1 / 4) - 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) *
          ((deriv χ r : ℝ) : ℂ)) * Wa r
    have hf_cut_cont : ContinuousOn f_cut' (Set.Icc (0 : ℝ) 1) := by
      have hc_χ := hχ_sm.continuous
      have hc_χ' := hχ'_sm.continuous
      have hc_χ'' := hχ''_sm.continuous
      have hc_Wa := hWa.continuous
      have hc_Wa' := hWa'.continuous
      have hc_Ua := hUa.continuous
      refine Continuous.continuousOn ?_
      dsimp only [f_cut']
      have hmax_ne : ∀ r : ℝ, max r (1 / 4) ≠ 0 := fun r => by
        have : (1 / 4 : ℝ) ≤ max r (1 / 4) := le_max_right _ _
        linarith
      have hN_ne : ∀ r : ℝ, (n : ℝ) ^ 2 + r ^ 2 * l ^ 2 ≠ 0 := fun r => by positivity
      fun_prop (disch := assumption)
    have hf_cut_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1, radDop n l w_cut r = f_cut' r := by
      intro r hr
      -- Product rule for `deriv w_cut` and `deriv (deriv w_cut)`
      have hχ_d1 : ∀ t, HasDerivAt (fun s => (χ s : ℂ)) ((deriv χ t : ℝ) : ℂ) t := fun t =>
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hχ_sm.differentiable (by simp) t).hasDerivAt)
      have hχ_d2 : ∀ t, HasDerivAt (fun s => ((deriv χ s : ℝ) : ℂ)) ((deriv (deriv χ) t : ℝ) : ℂ) t := fun t =>
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hχ'_sm.differentiable (by simp) t).hasDerivAt)
      have hWa_d1 : ∀ t, HasDerivAt Wa (deriv Wa t) t := fun t => (hWa.differentiable (by simp) t).hasDerivAt
      have hWa_d2 : ∀ t, HasDerivAt (deriv Wa) (deriv (deriv Wa) t) t := fun t => (hWa'.differentiable (by simp) t).hasDerivAt
      have hd1_eq : deriv w_cut = fun t => ((deriv χ t : ℝ) : ℂ) * Wa t + (χ t : ℂ) * deriv Wa t := by
        ext t; exact ((hχ_d1 t).mul (hWa_d1 t)).deriv
      have hd2_eq : deriv (deriv w_cut) r =
          ((deriv (deriv χ) r : ℝ) : ℂ) * Wa r + 2 * ((deriv χ r : ℝ) : ℂ) * deriv Wa r + (χ r : ℂ) * deriv (deriv Wa) r := by
        rw [hd1_eq]
        have h1 := ((hχ_d2 r).mul (hWa_d1 r)).add ((hχ_d1 r).mul (hWa_d2 r))
        convert h1.deriv using 1; ring
      have hODE_r := hODE r hr
      unfold radDop at hODE_r ⊢
      rw [hd2_eq, hd1_eq]
      have hmax_eq : (1 / (r : ℂ)) * ((deriv χ r : ℝ) : ℂ) = ((1 / max r (1 / 4) : ℝ) : ℂ) * ((deriv χ r : ℝ) : ℂ) := by
        by_cases hr12 : r < 1 / 2
        · rw [hχ'_zero_inner r ⟨hr.1, hr12⟩]; simp
        · push Not at hr12
          rw [max_eq_left (by linarith)]; push_cast; rfl
      have ha_cast : (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) =
          (((2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
      dsimp only [f_cut', w_cut]
      rw [← hODE_r]
      have hmax_eq2 : (1 / (r : ℂ)) * ((deriv χ r : ℝ) : ℂ) =
          (((max r (1 / 4) : ℝ) : ℂ))⁻¹ * ((deriv χ r : ℝ) : ℂ) := by
        rw [hmax_eq, one_div, Complex.ofReal_inv]
      push_cast
      linear_combination hmax_eq2 * Wa r
    -- Bound `radL2 f_cut' ≤ C_cut * A^{-3/2}`!
    have hf_cut_L2 : radL2 f_cut' ≤ C_cut * A ^ (-(3 / 2 : ℝ)) := by
      -- Triangle inequality on `f_cut'`: `‖f_cut' r‖ ≤ 4*(1-r)*‖Ua r‖ + 2*M1*‖Wa' r‖ + (M2 + 6*M1)*‖Wa r‖`
      -- (since on `r ≥ 3/4`, `χ = χ' = χ'' = 0`; on `r < 3/4`, `1 - r ≥ 1/4` so `χ ≤ 4(1-r)`;
      --  on `r ∈ [1/2, 3/4]`, `1/max(r,1/4) ≤ 2` and `a ≤ 4` so `|1/max - a| ≤ 6`!)
      have hpt_f : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          ‖f_cut' r‖ ≤ 4 * (1 - r) * ‖Ua r‖ + 2 * M1 * ‖deriv Wa r‖ + (M2 + 6 * M1) * ‖Wa r‖ := by
        intro r hr
        have hχ_nn : 0 ≤ χ r := b.nonneg
        have hχ_le1 : χ r ≤ 1 := b.le_one
        have h1 : ‖(χ r : ℂ) * Ua r‖ ≤ 4 * (1 - r) * ‖Ua r‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ_nn]
          by_cases hr34 : 3 / 4 ≤ r
          · rw [hχ_supp_0 r hr34, zero_mul]; have := hr.2; positivity
          · push Not at hr34
            have : χ r ≤ 4 * (1 - r) := by linarith
            exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have h2 : ‖2 * ((deriv χ r : ℝ) : ℂ) * deriv Wa r‖ ≤ 2 * M1 * ‖deriv Wa r‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real]
          have hM1r := hM1 r (Set.Ioo_subset_Icc_self hr)
          nlinarith [norm_nonneg (deriv Wa r)]
        have h3 : ‖(((deriv (deriv χ) r : ℝ) : ℂ) +
            (((1 / max r (1 / 4) - 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) *
              ((deriv χ r : ℝ) : ℂ)) * Wa r‖ ≤ (M2 + 6 * M1) * ‖Wa r‖ := by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hM2r : ‖((deriv (deriv χ) r : ℝ) : ℂ)‖ ≤ M2 := by
            rw [Complex.norm_real]; exact hM2 r (Set.Ioo_subset_Icc_self hr)
          have hM1r : ‖((deriv χ r : ℝ) : ℂ)‖ ≤ M1 := by
            rw [Complex.norm_real]; exact hM1 r (Set.Ioo_subset_Icc_self hr)
          have hcoeff6 : ‖(((1 / max r (1 / 4) - 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) * ((deriv χ r : ℝ) : ℂ)‖ ≤ 6 * M1 := by
            by_cases hr12 : r < 1 / 2
            · rw [hχ'_zero_inner r ⟨hr.1, hr12⟩]; simp; positivity
            · push Not at hr12
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, max_eq_left (by linarith)]
              have ha4 := (coeff_a_bounds hn hl.le hr.1.le).2.1 hr12
              have ha0 : 0 ≤ 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by have := hr.1; positivity
              have hinv2 : 0 ≤ 1 / r ∧ 1 / r ≤ 2 := ⟨by positivity, (div_le_iff₀ hr.1).mpr (by linarith)⟩
              have habs : |1 / r - 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)| ≤ 6 := by
                rw [abs_le]; constructor <;> linarith
              exact mul_le_mul habs hM1r (norm_nonneg _) (by norm_num)
          exact le_trans (norm_add_le _ _) (add_le_add hM2r hcoeff6)
        exact le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add h1 h2)) h3)
      -- Bound `radL2 f_cut'` via 3-term weighted Minkowski `(x+y+z)²` using `weighted_cs_Ioo` on continuous functions
      let x : ℝ → ℝ := fun r => 4 * (1 - r) * ‖Ua r‖
      let y : ℝ → ℝ := fun r => 2 * M1 * ‖deriv Wa r‖
      let z : ℝ → ℝ := fun r => (M2 + 6 * M1) * ‖Wa r‖
      have hx_c : Continuous x := by have := hUa.continuous; fun_prop
      have hy_c : Continuous y := by have := hWa'.continuous; fun_prop
      have hz_c : Continuous z := by have := hWa.continuous; fun_prop
      have hcs2 : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ u r ∧ 0 ≤ v r) →
          (∫ r in Set.Ioo (0 : ℝ) 1, r * u r * v r) ≤
            Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * u r ^ 2) *
            Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * v r ^ 2) := by
        intro u v hu hv huv_nn
        refine weighted_cs_Ioo (cont_intOn_Ioo (by fun_prop))
          (cont_intOn_Ioo (by fun_prop))
          (fun r hr => mul_nonneg hr.1.le (sq_nonneg _))
          (fun r hr => mul_nonneg hr.1.le (sq_nonneg _))
          (cont_intOn_Ioo (by fun_prop)) fun r hr => ?_
        rw [← Real.sqrt_mul (mul_nonneg hr.1.le (sq_nonneg _))]
        have heq : (r * u r ^ 2) * (r * v r ^ 2) = (r * u r * v r) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (mul_nonneg (mul_nonneg hr.1.le (huv_nn r hr).1) (huv_nn r hr).2)]
      have hxyz_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ x r ∧ 0 ≤ y r ∧ 0 ≤ z r := fun r hr =>
        ⟨by have := hr.2; positivity, by positivity, by positivity⟩
      have hsq_bound : radL2Sq f_cut' ≤
          (Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) +
           Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) +
           Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2)) ^ 2 := by
        have hmono : radL2Sq f_cut' ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r * (x r + y r + z r) ^ 2 := by
          refine setIntegral_mono_on
            (contOn_intOn_Ioo (ContinuousOn.mul continuousOn_id (ContinuousOn.pow (ContinuousOn.norm hf_cut_cont) 2)))
            (cont_intOn_Ioo (by fun_prop)) measurableSet_Ioo fun r hr => ?_
          have h1 := hpt_f r hr
          have hsq : ‖f_cut' r‖ ^ 2 ≤ (x r + y r + z r) ^ 2 := by
            have : 0 ≤ x r + y r + z r := by linarith [(hxyz_nn r hr).1, (hxyz_nn r hr).2.1, (hxyz_nn r hr).2.2]
            nlinarith [norm_nonneg (f_cut' r)]
          exact mul_le_mul_of_nonneg_left hsq hr.1.le
        have hexp : (∫ r in Set.Ioo (0 : ℝ) 1, r * (x r + y r + z r) ^ 2) =
            (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) +
            (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) +
            (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2) +
            2 * (∫ r in Set.Ioo (0 : ℝ) 1, r * x r * y r) +
            2 * (∫ r in Set.Ioo (0 : ℝ) 1, r * x r * z r) +
            2 * (∫ r in Set.Ioo (0 : ℝ) 1, r * y r * z r) := by
          have hfn : (fun r => r * (x r + y r + z r) ^ 2) =
              fun r => (((((r * x r ^ 2 + r * y r ^ 2) + r * z r ^ 2) +
                2 * (r * x r * y r)) + 2 * (r * x r * z r)) + 2 * (r * y r * z r)) := by
            ext r; ring
          rw [hfn,
            integral_add (cont_intOn_Ioo (by fun_prop)) (cont_intOn_Ioo (by fun_prop)),
            integral_add (cont_intOn_Ioo (by fun_prop)) (cont_intOn_Ioo (by fun_prop)),
            integral_add (cont_intOn_Ioo (by fun_prop)) (cont_intOn_Ioo (by fun_prop)),
            integral_add (cont_intOn_Ioo (by fun_prop)) (cont_intOn_Ioo (by fun_prop)),
            integral_add (cont_intOn_Ioo (by fun_prop)) (cont_intOn_Ioo (by fun_prop)),
            integral_const_mul, integral_const_mul, integral_const_mul]
        have hX_nn : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
        have hY_nn : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
        have hZ_nn : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
        have hxy := hcs2 x y hx_c hy_c fun r hr => ⟨(hxyz_nn r hr).1, (hxyz_nn r hr).2.1⟩
        have hxz := hcs2 x z hx_c hz_c fun r hr => ⟨(hxyz_nn r hr).1, (hxyz_nn r hr).2.2⟩
        have hyz := hcs2 y z hy_c hz_c fun r hr => ⟨(hxyz_nn r hr).2.1, (hxyz_nn r hr).2.2⟩
        have hrhs : (Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) +
            Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) +
            Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2)) ^ 2 =
            (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) +
            (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) +
            (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2) +
            2 * (Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) * Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2)) +
            2 * (Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) * Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2)) +
            2 * (Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) * Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2)) := by
          have h1 := Real.sq_sqrt hX_nn
          have h2 := Real.sq_sqrt hY_nn
          have h3 := Real.sq_sqrt hZ_nn
          nlinarith
        linarith
      have hX_le : Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) ≤ 4 * K_ua * A ^ (-(3 / 2 : ℝ)) := by
        have hfn : (fun r => r * x r ^ 2) = fun r => 16 * ((1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2)) := by
          ext r; dsimp only [x]; ring
        rw [hfn, integral_const_mul, Real.sqrt_mul (by norm_num)]
        have hpow : Real.sqrt (A ^ (-3 : ℝ)) = A ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]; norm_num
        have h1 : Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ 2 * (r * ‖Ua r‖ ^ 2)) ≤ K_ua * A ^ (-(3 / 2 : ℝ)) := by
          calc _ ≤ Real.sqrt ((2 * C / c ^ 2) * A ^ (-3 : ℝ)) := Real.sqrt_le_sqrt hUa_wt
            _ = K_ua * A ^ (-(3 / 2 : ℝ)) := by rw [Real.sqrt_mul (by positivity), hpow]
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h16]; nlinarith
      have hY_le : Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) ≤ 2 * M1 * C_Em * A ^ (-(3 / 2 : ℝ)) := by
        have hfn : (fun r => r * y r ^ 2) = fun r => (2 * M1) ^ 2 * (r * ‖deriv Wa r‖ ^ 2) := by
          ext r; dsimp only [y]; ring
        rw [hfn, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have h1 := le_trans hderiv_radL2 hEm_bound
        change 2 * M1 * radL2 (deriv Wa) ≤ _
        nlinarith
      have hZ_le : Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2) ≤
          (M2 + 6 * M1) * Real.sqrt 2 * C_Em * A ^ (-(3 / 2 : ℝ)) := by
        have hfn : (fun r => r * z r ^ 2) = fun r => (M2 + 6 * M1) ^ 2 * (r * ‖Wa r‖ ^ 2) := by
          ext r; dsimp only [z]; ring
        rw [hfn, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have h1 : radL2 Wa ≤ Real.sqrt 2 * C_Em * A ^ (-(3 / 2 : ℝ)) := by
          have hm1 : 1 ≤ m := le_trans hn1 (by dsimp only [m]; linarith)
          have hrad_nn : 0 ≤ radL2 Wa := Real.sqrt_nonneg _
          have h2 := hm_radL2 Wa hWa hWa0
          have h3 : radL2 Wa ≤ m * radL2 Wa := by nlinarith [hm1, hrad_nn]
          have h4 : Real.sqrt 2 * radEm n l Wa ≤ Real.sqrt 2 * (C_Em * A ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hEm_bound (Real.sqrt_nonneg _)
          linarith
        change (M2 + 6 * M1) * radL2 Wa ≤ _
        nlinarith
      unfold radL2
      calc Real.sqrt (radL2Sq f_cut')
          ≤ Real.sqrt ((Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) +
              Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) +
              Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_bound
        _ = Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * x r ^ 2) +
            Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * y r ^ 2) +
            Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1, r * z r ^ 2) := Real.sqrt_sq (by positivity)
        _ ≤ C_cut * A ^ (-(3 / 2 : ℝ)) := by dsimp only [C_cut]; linarith
    -- Test `𝒟(w_cut) = f_cut'` with `w_cut` via `coercivity_D_op` + `hm_radL2`:
    -- `(1/2) E_m(w_cut)² ≤ radL2 w_cut * radL2 f_cut' ≤ (√2 / m) E_m(w_cut) * C_cut A^{-3/2}`
    -- ⇒ `m * E_m(w_cut) ≤ 2 √2 * C_cut * A^{-3/2}`!
    have hEm_cut : m * radEm n l w_cut ≤ 2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ)) := by
      have hcoerc := coercivity_D_op hn hw_cut_sm hw_cut_0 hw_cut_1 hf_cut_cont hf_cut_eq
      have hEm_sq : radEm n l w_cut ^ 2 = ∫ r in Set.Ioo (0 : ℝ) 1,
          r * ‖deriv w_cut r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w_cut r‖ ^ 2 :=
        Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun r hr => by have := hr.1; positivity)
      rw [← hEm_sq] at hcoerc
      have hcs : (∫ r in Set.Ioo (0 : ℝ) 1, -(r * (conj (w_cut r) * f_cut' r).re)) ≤
          radL2 w_cut * radL2 f_cut' := by
        unfold radL2 radL2Sq
        refine weighted_cs_Ioo
          (cont_intOn_Ioo (by have := hw_cut_sm.continuous; fun_prop))
          (contOn_intOn_Ioo (ContinuousOn.mul continuousOn_id (ContinuousOn.pow (ContinuousOn.norm hf_cut_cont) 2)))
          (fun r hr => mul_nonneg hr.1.le (sq_nonneg _))
          (fun r hr => mul_nonneg hr.1.le (sq_nonneg _))
          (contOn_intOn_Ioo (ContinuousOn.neg (ContinuousOn.mul continuousOn_id
            (Complex.continuous_re.comp_continuousOn
              ((Complex.continuous_conj.comp_continuousOn hw_cut_sm.continuous.continuousOn).mul hf_cut_cont))))) ?_
        intro r hr
        have hre : -(conj (w_cut r) * f_cut' r).re ≤ ‖w_cut r‖ * ‖f_cut' r‖ := by
          calc -(conj (w_cut r) * f_cut' r).re ≤ |(conj (w_cut r) * f_cut' r).re| := neg_le_abs _
            _ ≤ ‖conj (w_cut r) * f_cut' r‖ := Complex.abs_re_le_norm _
            _ = ‖w_cut r‖ * ‖f_cut' r‖ := by rw [norm_mul, RCLike.norm_conj]
        rw [← Real.sqrt_mul (mul_nonneg hr.1.le (sq_nonneg _))]
        dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
        have heq : (r * ‖w_cut r‖ ^ 2) * (r * ‖f_cut' r‖ ^ 2) = (r * (‖w_cut r‖ * ‖f_cut' r‖)) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by have := hr.1; positivity)]
        nlinarith [hr.1]
      have hm_w := hm_radL2 w_cut hw_cut_sm hw_cut_0
      have hrad_cut_nn : 0 ≤ radEm n l w_cut := Real.sqrt_nonneg _
      have h1 : (1 / 2 : ℝ) * m * radEm n l w_cut ^ 2 ≤ Real.sqrt 2 * radEm n l w_cut * (C_cut * A ^ (-(3 / 2 : ℝ))) := by
        have hm_mul := mul_le_mul_of_nonneg_left (le_trans hcoerc hcs) hm_pos.le
        have hprod : m * (radL2 w_cut * radL2 f_cut') ≤ (Real.sqrt 2 * radEm n l w_cut) * (C_cut * A ^ (-(3 / 2 : ℝ))) := by
          calc m * (radL2 w_cut * radL2 f_cut') = (m * radL2 w_cut) * radL2 f_cut' := by ring
            _ ≤ (Real.sqrt 2 * radEm n l w_cut) * (C_cut * A ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul hm_w hf_cut_L2 (Real.sqrt_nonneg _) (by positivity)
        linarith
      by_cases hEm0 : radEm n l w_cut = 0
      · rw [hEm0, mul_zero]; positivity
      · have hEm_pos : 0 < radEm n l w_cut := lt_of_le_of_ne hrad_cut_nn (Ne.symm hEm0)
        nlinarith
    -- Combine inner `(0, 1/2]` (`a ≤ l/n ≤ m` and `w_cut' = Wa'`) with outer `(1/2, 1)` (`a ≤ 4`)!
    have ha_int : IntegrableOn
        (fun r : ℝ => r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1) := by
      refine contOn_intOn_Ioo ?_
      have := hWa'.continuous
      refine ContinuousOn.mul continuousOn_id (ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.mul ?_ this.continuousOn)) 2)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun (r : ℝ) _ => ?_
      rw [show ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) = (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hsplit_a : radL2Sq (fun r => (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r) =
        (∫ r in Set.Ioc (0 : ℝ) (1 / 2), r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) +
        (∫ r in Set.Ioc (1 / 2 : ℝ) 1, r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) := by
      unfold radL2Sq
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hU : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2) 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
      have hint_Ioc := (integrableOn_Ioo_iff_integrableOn_Ioc).mp ha_int
      rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
        (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left (by norm_num)))]
    have houter_a : (∫ r in Set.Ioc (1 / 2 : ℝ) 1,
        r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
        (4 * C_Em * A ^ (-(3 / 2 : ℝ))) ^ 2 := by
      have h1 : (∫ r in Set.Ioc (1 / 2 : ℝ) 1,
          r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
          16 * radL2Sq (deriv Wa) := by
        unfold radL2Sq
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        have hsub : (∫ r in Set.Ioc (1 / 2 : ℝ) 1,
            r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
            ∫ r in Set.Ioc (1 / 2 : ℝ) 1, 16 * (r * ‖deriv Wa r‖ ^ 2) := by
          refine setIntegral_mono_on (((integrableOn_Ioo_iff_integrableOn_Ioc).mp ha_int).mono_set (Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
            (Continuous.integrableOn_Ioc (by have := hWa'.continuous; fun_prop)) measurableSet_Ioc fun r hr => ?_
          have hr_pos : 0 < r := lt_trans (by norm_num) hr.1
          have hnorm_a : ‖2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)‖ =
              2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by
            rw [show 2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) =
              (((2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [norm_mul, mul_pow, hnorm_a]
          have ha4 := (coeff_a_bounds hn hl.le hr_pos.le).2.1 hr.1.le
          have ha0 : 0 ≤ 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by positivity
          have ha4_sq : (2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) ^ 2 ≤ 16 := by nlinarith [ha4, ha0]
          have hmul := mul_le_mul_of_nonneg_right ha4_sq (mul_nonneg hr_pos.le (sq_nonneg ‖deriv Wa r‖))
          linarith
        refine le_trans hsub (setIntegral_mono_set
          (Continuous.integrableOn_Ioc (by have := hWa'.continuous; fun_prop)) ?_
          (Eventually.of_forall (Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have := hr.1; positivity
      have h2 := le_trans hderiv_radL2 hEm_bound
      have hrad_d_nn : 0 ≤ radL2 (deriv Wa) := Real.sqrt_nonneg _
      have hsq : radL2Sq (deriv Wa) = radL2 (deriv Wa) ^ 2 :=
        (Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _))).symm
      rw [hsq] at h1
      have hsq2 : radL2 (deriv Wa) ^ 2 ≤ (C_Em * A ^ (-(3 / 2 : ℝ))) ^ 2 := by nlinarith [h2, hrad_d_nn]
      nlinarith only [h1, hsq2]
    have hinner_a : (∫ r in Set.Ioc (0 : ℝ) (1 / 2),
        r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
        (2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ))) ^ 2 := by
      have hwcut_deriv_eq : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv w_cut r = deriv Wa r := by
        intro r hr
        have hev : w_cut =ᶠ[𝓝 r] Wa := by
          filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
          simp [w_cut, hχ_one s (Set.Ioo_subset_Icc_self hs)]
        exact hev.deriv_eq
      have h1 : (∫ r in Set.Ioc (0 : ℝ) (1 / 2),
          r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
          m ^ 2 * radEm n l w_cut ^ 2 := by
        have hEm_sq : radEm n l w_cut ^ 2 = ∫ r in Set.Ioo (0 : ℝ) 1,
            r * ‖deriv w_cut r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w_cut r‖ ^ 2 :=
          Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun r hr => by have := hr.1; positivity)
        have hw_cut'_cont : Continuous (deriv w_cut) := (contDiff_infty_iff_deriv.mp hw_cut_sm).2.continuous
        have hw_cut'_int : IntegrableOn (fun r : ℝ => r * ‖deriv w_cut r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
          cont_intOn_Ioo (continuous_id.mul (hw_cut'_cont.norm.pow 2))
        have hcut_deriv_le : radL2Sq (deriv w_cut) ≤ radEm n l w_cut ^ 2 := by
          rw [hEm_sq]; unfold radL2Sq
          refine setIntegral_mono_on hw_cut'_int
            (radEm_integrable hw_cut_sm hw_cut_0) measurableSet_Ioo fun r hr => ?_
          have := hr.1; linarith [show 0 ≤ ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w_cut r‖ ^ 2 by positivity]
        have hsub : (∫ r in Set.Ioc (0 : ℝ) (1 / 2),
            r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
            m ^ 2 * radL2Sq (deriv w_cut) := by
          rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
          unfold radL2Sq
          rw [← integral_const_mul]
          have hsub1 : (∫ r in Set.Ioo (0 : ℝ) (1 / 2),
              r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) ≤
              ∫ r in Set.Ioo (0 : ℝ) (1 / 2), m ^ 2 * (r * ‖deriv w_cut r‖ ^ 2) := by
            refine setIntegral_mono_on (ha_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)))
              ((hw_cut'_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).const_mul (m ^ 2))
              measurableSet_Ioo fun r hr => ?_
            rw [hwcut_deriv_eq r hr]
            have hnorm_a : ‖2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)‖ =
                2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by
              rw [show 2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) =
                (((2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hr.1; positivity)]
            rw [norm_mul, mul_pow, hnorm_a]
            have ha_le_m : 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) ≤ m := by
              have ha_ln := (coeff_a_bounds hn hl.le hr.1.le).2.2
              have hln_le : l / (n : ℝ) ≤ l := div_le_self hl.le hn1
              dsimp only [m]; linarith
            have ha0 : 0 ≤ 2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2) := by have := hr.1; positivity
            have ha_sq : (2 * r * l ^ 2 / ((n : ℝ) ^ 2 + r ^ 2 * l ^ 2)) ^ 2 ≤ m ^ 2 :=
              pow_le_pow_left₀ ha0 ha_le_m 2
            have hmul := mul_le_mul_of_nonneg_right ha_sq (mul_nonneg hr.1.le (sq_nonneg ‖deriv Wa r‖))
            linarith
          refine le_trans hsub1 (setIntegral_mono_set
            (hw_cut'_int.const_mul (m ^ 2)) ?_
            (Eventually.of_forall (Set.Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))))
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have := hr.1; positivity
        exact le_trans hsub (mul_le_mul_of_nonneg_left hcut_deriv_le (sq_nonneg m))
      have hsq_cut : m ^ 2 * radEm n l w_cut ^ 2 ≤ (2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ))) ^ 2 := by
        have hnn : 0 ≤ m * radEm n l w_cut := mul_nonneg hm_pos.le (Real.sqrt_nonneg _)
        have hpow : m ^ 2 * radEm n l w_cut ^ 2 = (m * radEm n l w_cut) ^ 2 := by ring
        rw [hpow]
        exact pow_le_pow_left₀ hnn hEm_cut 2
      exact le_trans h1 hsq_cut
    -- Combine inner and outer squares via `√(p² + q²) ≤ p + q ≤ C2 * A^{-3/2}`!
    unfold radL2
    have hcomb_sq : radL2Sq (fun r => (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r) ≤
        ((4 * C_Em + 2 * Real.sqrt 2 * C_cut) * A ^ (-(3 / 2 : ℝ))) ^ 2 := by
      rw [hsplit_a]
      have hnn1 : 0 ≤ 4 * C_Em * A ^ (-(3 / 2 : ℝ)) := by positivity
      have hnn2 : 0 ≤ 2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ)) := by positivity
      have hsum_le : (2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ))) ^ 2 + (4 * C_Em * A ^ (-(3 / 2 : ℝ))) ^ 2 ≤
          ((4 * C_Em + 2 * Real.sqrt 2 * C_cut) * A ^ (-(3 / 2 : ℝ))) ^ 2 := by
        have hcross : 0 ≤ 2 * (4 * C_Em * A ^ (-(3 / 2 : ℝ))) * (2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ))) :=
          by positivity
        linarith [show ((4 * C_Em + 2 * Real.sqrt 2 * C_cut) * A ^ (-(3 / 2 : ℝ))) ^ 2 =
          (4 * C_Em * A ^ (-(3 / 2 : ℝ))) ^ 2 +
          2 * (4 * C_Em * A ^ (-(3 / 2 : ℝ))) * (2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ))) +
          (2 * Real.sqrt 2 * C_cut * A ^ (-(3 / 2 : ℝ))) ^ 2 by ring]
      exact le_trans (add_le_add hinner_a houter_a) hsum_le
    calc Real.sqrt (radL2Sq _)
        ≤ Real.sqrt (((4 * C_Em + 2 * Real.sqrt 2 * C_cut) * A ^ (-(3 / 2 : ℝ))) ^ 2) := Real.sqrt_le_sqrt hcomb_sq
      _ = (4 * C_Em + 2 * Real.sqrt 2 * C_cut) * A ^ (-(3 / 2 : ℝ)) := Real.sqrt_sq (by positivity)
      _ ≤ C2 * A ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## 4. Non-Axisymmetric (`n ≥ 1`) Short-Wave Multiplier with `U_a - U_a = 0` and `q^{-7/24}` -/

/-- Auxiliary lemma: Minkowski inequality for `radL2` on `(0, 1)`. -/
private lemma radL2_bound_sum {h f g : ℝ → ℂ}
    (hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖h r‖ ≤ ‖f r‖ + ‖g r‖)
    (hh : IntegrableOn (fun r => r * ‖h r‖ ^ 2) (Set.Ioo 0 1))
    (hf : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo 0 1))
    (hg : IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Set.Ioo 0 1)) :
    radL2 h ≤ radL2 f + radL2 g := by
  have hnn_f : 0 ≤ radL2Sq f :=
    setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
  have hnn_g : 0 ≤ radL2Sq g :=
    setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
  have hparam : ∀ t : ℝ, 0 < t →
      radL2Sq h ≤ (1 + t) * radL2Sq f + (1 + t⁻¹) * radL2Sq g := by
    intro t ht
    have hmono : radL2Sq h ≤ ∫ r in Set.Ioo (0 : ℝ) 1,
        ((1 + t) * (r * ‖f r‖ ^ 2) + (1 + t⁻¹) * (r * ‖g r‖ ^ 2)) := by
      refine setIntegral_mono_on hh ((hf.const_mul _).add (hg.const_mul _)) measurableSet_Ioo fun r hr => ?_
      have htri := hpt r hr
      have hsq : ‖h r‖ ^ 2 ≤ (‖f r‖ + ‖g r‖) ^ 2 := by nlinarith [norm_nonneg (h r)]
      have ham : 2 * ‖f r‖ * ‖g r‖ ≤ t * ‖f r‖ ^ 2 + t⁻¹ * ‖g r‖ ^ 2 := by
        have h0 : 0 ≤ (Real.sqrt t * ‖f r‖ - (Real.sqrt t)⁻¹ * ‖g r‖) ^ 2 := sq_nonneg _
        have hrt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
        have hinv : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hrt]
        have hprod : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
        have hexp : (Real.sqrt t * ‖f r‖ - (Real.sqrt t)⁻¹ * ‖g r‖) ^ 2 =
            t * ‖f r‖ ^ 2 - 2 * ‖f r‖ * ‖g r‖ + t⁻¹ * ‖g r‖ ^ 2 := by
          calc (Real.sqrt t * ‖f r‖ - (Real.sqrt t)⁻¹ * ‖g r‖) ^ 2
              = (Real.sqrt t) ^ 2 * ‖f r‖ ^ 2 - 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖f r‖ * ‖g r‖) +
                  ((Real.sqrt t)⁻¹) ^ 2 * ‖g r‖ ^ 2 := by ring
            _ = t * ‖f r‖ ^ 2 - 2 * ‖f r‖ * ‖g r‖ + t⁻¹ * ‖g r‖ ^ 2 := by rw [hrt, hinv, hprod]; ring
        linarith
      have h1 : ‖h r‖ ^ 2 ≤ (1 + t) * ‖f r‖ ^ 2 + (1 + t⁻¹) * ‖g r‖ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hr.1.le
      linarith
    rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hsq_le : radL2Sq h ≤ (radL2 f + radL2 g) ^ 2 := by
    by_cases hf0 : radL2 f = 0
    · have hfsq : radL2Sq f = 0 := by
        have := Real.sq_sqrt hnn_f; rw [show Real.sqrt (radL2Sq f) = radL2 f from rfl, hf0] at this; linarith
      by_contra hlt; push Not at hlt
      set δ := radL2Sq h - radL2Sq g
      have hδ : 0 < δ := by
        have hgsq : (radL2 g) ^ 2 = radL2Sq g := Real.sq_sqrt hnn_g
        rw [hf0, zero_add, hgsq] at hlt; dsimp only [δ]; linarith
      have h1 := hparam (max 1 (2 * radL2Sq g / δ + 1)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      rw [hfsq, mul_zero, zero_add] at h1
      have ht_big : 2 * radL2Sq g / δ < max 1 (2 * radL2Sq g / δ + 1) := by
        have := le_max_right (1 : ℝ) (2 * radL2Sq g / δ + 1); linarith
      have ht_pos : 0 < max 1 (2 * radL2Sq g / δ + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hinv_le : (max 1 (2 * radL2Sq g / δ + 1))⁻¹ * radL2Sq g ≤ δ / 2 := by
        rw [inv_mul_eq_div, div_le_iff₀ ht_pos]
        have h2 : 2 * radL2Sq g ≤ δ * max 1 (2 * radL2Sq g / δ + 1) := by
          have := (div_lt_iff₀ hδ).mp ht_big; linarith
        linarith
      dsimp only [δ] at hinv_le; linarith
    · by_cases hg0 : radL2 g = 0
      · have hgsq : radL2Sq g = 0 := by
          have := Real.sq_sqrt hnn_g; rw [show Real.sqrt (radL2Sq g) = radL2 g from rfl, hg0] at this; linarith
        by_contra hlt; push Not at hlt
        set δ := radL2Sq h - radL2Sq f
        have hδ : 0 < δ := by
          have hfsq : (radL2 f) ^ 2 = radL2Sq f := Real.sq_sqrt hnn_f
          rw [hg0, add_zero, hfsq] at hlt; dsimp only [δ]; linarith
        have hfpos : 0 < radL2Sq f := lt_of_le_of_ne hnn_f (fun h0 => hf0 (by simp [radL2, ← h0]))
        have h1 := hparam (δ / (2 * radL2Sq f)) (by positivity)
        rw [hgsq, mul_zero, add_zero] at h1
        have : (δ / (2 * radL2Sq f)) * radL2Sq f = δ / 2 := by field_simp [hfpos.ne']
        dsimp only [δ] at this h1; linarith
      · have hf_pos : 0 < radL2 f := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hf0)
        have hg_pos : 0 < radL2 g := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hg0)
        have h1 := hparam (radL2 g / radL2 f) (div_pos hg_pos hf_pos)
        have hfsq : radL2Sq f = (radL2 f) ^ 2 := (Real.sq_sqrt hnn_f).symm
        have hgsq : radL2Sq g = (radL2 g) ^ 2 := (Real.sq_sqrt hnn_g).symm
        rw [hfsq, hgsq] at h1
        have heq : (1 + radL2 g / radL2 f) * (radL2 f) ^ 2 + (1 + (radL2 g / radL2 f)⁻¹) * (radL2 g) ^ 2 =
            (radL2 f + radL2 g) ^ 2 := by field_simp [hf_pos.ne', hg_pos.ne']; ring
        linarith
  rw [radL2]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_le⟩

/-- Auxiliary lemma: Scaling `radL2 (c • f) = c * radL2 f` for `0 ≤ c`. -/
private lemma radL2_smul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℂ) :
    radL2 (fun r => (c : ℂ) * f r) = c * radL2 f := by
  have hsq : radL2Sq (fun r => (c : ℂ) * f r) = c ^ 2 * radL2Sq f := by
    unfold radL2Sq
    have hcongr : ∀ r : ℝ, r * ‖(c : ℂ) * f r‖ ^ 2 = c ^ 2 * (r * ‖f r‖ ^ 2) := fun r => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp_rw [hcongr]
    exact integral_const_mul (c ^ 2) _
  unfold radL2
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Auxiliary lemma: Exact wall cancellation `Ua - Ua = 0` in eq. (3.4) yielding `W_L2` and `2 l vz_L2` bounds. -/
private lemma nonaxisym_wall_cancel
    {n : ℕ} {l beta normArt normErr W_art_L2 aW_art_L2 W_L2 vz_L2 : ℝ}
    {W W_rem W1 W1_rem U U_rem vz Wa Ua : ℝ → ℂ}
    (hl : 0 < l) (hbeta_nn : 0 ≤ beta)
    (hWrem_sm : ContDiff ℝ ∞ W_rem) (hWa_sm : ContDiff ℝ ∞ Wa)
    (hW_split : ∀ r, W r = W_rem r + (beta : ℂ) * Wa r)
    (hW1_split : ∀ r, W1 r = W1_rem r + (beta : ℂ) * Ua r)
    (hU_split : ∀ r, U r = U_rem r + (beta : ℂ) * Ua r)
    (hWrem_L2 : radL2 W_rem ≤ W_art_L2)
    (haWrem_L2 : radL2 (fun r => (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv W_rem r) ≤ aW_art_L2)
    (hUWrem_L2 : radL2 (fun r => U_rem r - W1_rem r) ≤ normArt + beta * normErr)
    (hWL2_eq : W_L2 = radL2 W) (hvzL2_eq : vz_L2 = radL2 vz)
    (hvz_id : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      2 * Complex.I * (l : ℂ) * vz r = U r - W1 r -
        (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv W r)
    (hint_Wrem : IntegrableOn (fun r : ℝ => r * ‖W_rem r‖ ^ 2) (Set.Ioo 0 1))
    (hint_Wa : IntegrableOn (fun r : ℝ => r * ‖Wa r‖ ^ 2) (Set.Ioo 0 1))
    (hint_UWrem : IntegrableOn (fun r : ℝ => r * ‖U_rem r - W1_rem r‖ ^ 2) (Set.Ioo 0 1))
    (hint_aWrem : IntegrableOn (fun r : ℝ => r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv W_rem r‖ ^ 2) (Set.Ioo 0 1))
    (hint_aWa : IntegrableOn (fun r : ℝ => r * ‖(2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r‖ ^ 2) (Set.Ioo 0 1))
    (hint_vz : IntegrableOn (fun r : ℝ => r * ‖vz r‖ ^ 2) (Set.Ioo 0 1)) :
    W_L2 ≤ W_art_L2 + beta * radL2 Wa ∧
    2 * l * vz_L2 ≤ (normArt + beta * normErr) + aW_art_L2 +
      beta * radL2 (fun r => (2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r) := by
  let aCoeff : ℝ → ℂ := fun r => 2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)
  constructor
  · rw [hWL2_eq]
    have hint_W : IntegrableOn (fun r => r * ‖W r‖ ^ 2) (Set.Ioo 0 1) := by
      have hW_sm : ContDiff ℝ ∞ W := by
        have heq : W = fun r => W_rem r + (beta : ℂ) * Wa r := funext hW_split
        rw [heq]; exact hWrem_sm.add (contDiff_const.mul hWa_sm)
      have hc : ContinuousOn (fun r : ℝ => r * ‖W r‖ ^ 2) (Set.Icc 0 1) := by
        have := hW_sm.continuous; fun_prop
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have htri := radL2_bound_sum (h := W) (f := W_rem) (g := fun r => (beta : ℂ) * Wa r)
      (fun r _ => by rw [hW_split r]; exact norm_add_le _ _)
      hint_W hint_Wrem
      (by
        have heq : (fun r => r * ‖(beta : ℂ) * Wa r‖ ^ 2) = fun r => beta ^ 2 * (r * ‖Wa r‖ ^ 2) := by
          ext r; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [heq]; exact hint_Wa.const_mul _)
    rw [radL2_smul hbeta_nn Wa] at htri
    linarith
  · have hderiv_W : ∀ r : ℝ, deriv W r = deriv W_rem r + (beta : ℂ) * deriv Wa r := by
      intro r
      have heq : W = fun t => W_rem t + (beta : ℂ) * Wa t := funext hW_split
      rw [heq]
      have hd1 := hWrem_sm.differentiable (by simp) r
      have hd2 := (hWa_sm.differentiable (by simp) r).const_mul (beta : ℂ)
      rw [deriv_fun_add hd1 hd2, deriv_const_mul _ (hWa_sm.differentiable (by simp) r)]
    have hpt_cancel : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        2 * Complex.I * (l : ℂ) * vz r =
          (U_rem r - W1_rem r) - aCoeff r * deriv W_rem r - (beta : ℂ) * (aCoeff r * deriv Wa r) := by
      intro r hr
      rw [hvz_id r hr, hU_split r, hW1_split r, hderiv_W r]
      ring
    let mid : ℝ → ℂ := fun r => ((‖U_rem r - W1_rem r‖ + ‖aCoeff r * deriv W_rem r‖ : ℝ) : ℂ)
    have hmid_norm : ∀ r : ℝ, ‖mid r‖ = ‖U_rem r - W1_rem r‖ + ‖aCoeff r * deriv W_rem r‖ := by
      intro r
      simp only [mid, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hint_mid : IntegrableOn (fun r => r * ‖mid r‖ ^ 2) (Set.Ioo 0 1) := by
      have hdom : IntegrableOn (fun r => 2 * (r * ‖U_rem r - W1_rem r‖ ^ 2) + 2 * (r * ‖aCoeff r * deriv W_rem r‖ ^ 2)) (Set.Ioo 0 1) :=
        (hint_UWrem.const_mul 2).add (hint_aWrem.const_mul 2)
      refine hdom.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun r => Real.sqrt (r * ‖U_rem r - W1_rem r‖ ^ 2)) (volume.restrict (Set.Ioo 0 1)) :=
          Real.continuous_sqrt.comp_aestronglyMeasurable hint_UWrem.aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun r => Real.sqrt (r * ‖aCoeff r * deriv W_rem r‖ ^ 2)) (volume.restrict (Set.Ioo 0 1)) :=
          Real.continuous_sqrt.comp_aestronglyMeasurable hint_aWrem.aestronglyMeasurable
        refine ((hm1.add hm2).pow 2).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        simp only [Pi.pow_apply, Pi.add_apply, hmid_norm r]
        rw [Real.sqrt_mul hr.1.le, Real.sqrt_mul hr.1.le,
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
            ← mul_add, mul_pow, Real.sq_sqrt hr.1.le]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _)), hmid_norm r]
        have hsq : (‖U_rem r - W1_rem r‖ + ‖aCoeff r * deriv W_rem r‖) ^ 2 ≤
            2 * ‖U_rem r - W1_rem r‖ ^ 2 + 2 * ‖aCoeff r * deriv W_rem r‖ ^ 2 := by
          nlinarith [sq_nonneg (‖U_rem r - W1_rem r‖ - ‖aCoeff r * deriv W_rem r‖)]
        have := mul_le_mul_of_nonneg_left hsq hr.1.le
        linarith
    have hint_2lvz : IntegrableOn (fun r => r * ‖((2 * l : ℝ) : ℂ) * vz r‖ ^ 2) (Set.Ioo 0 1) := by
      have heq : (fun r => r * ‖((2 * l : ℝ) : ℂ) * vz r‖ ^ 2) = fun r => (2 * l) ^ 2 * (r * ‖vz r‖ ^ 2) := by
        ext r; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [heq]; exact hint_vz.const_mul _
    have hint_baWa : IntegrableOn (fun r => r * ‖(beta : ℂ) * (aCoeff r * deriv Wa r)‖ ^ 2) (Set.Ioo 0 1) := by
      have heq : (fun r => r * ‖(beta : ℂ) * (aCoeff r * deriv Wa r)‖ ^ 2) =
          fun r => beta ^ 2 * (r * ‖aCoeff r * deriv Wa r‖ ^ 2) := by
        ext r; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [heq]; exact hint_aWa.const_mul _
    have htri1 : radL2 (fun r => ((2 * l : ℝ) : ℂ) * vz r) ≤
        radL2 mid + radL2 (fun r => (beta : ℂ) * (aCoeff r * deriv Wa r)) := by
      refine radL2_bound_sum (fun r hr => ?_) hint_2lvz hint_mid hint_baWa
      have h1 : ‖((2 * l : ℝ) : ℂ) * vz r‖ = ‖2 * Complex.I * (l : ℂ) * vz r‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * l), Real.norm_eq_abs, abs_of_pos hl]
        norm_num
      rw [h1, hpt_cancel r hr, hmid_norm r]
      have h2 := norm_sub_le ((U_rem r - W1_rem r) - aCoeff r * deriv W_rem r) ((beta : ℂ) * (aCoeff r * deriv Wa r))
      have h3 := norm_sub_le (U_rem r - W1_rem r) (aCoeff r * deriv W_rem r)
      linarith
    have htri2 : radL2 mid ≤ radL2 (fun r => U_rem r - W1_rem r) + radL2 (fun r => aCoeff r * deriv W_rem r) :=
      radL2_bound_sum (fun r _ => by rw [hmid_norm r]) hint_mid hint_UWrem hint_aWrem
    rw [radL2_smul (by positivity : 0 ≤ 2 * l) vz, radL2_smul hbeta_nn _, ← hvzL2_eq] at htri1
    linarith

/-- Auxiliary lemma: Pure real-scalar assembly of Step 6 for `nonaxisym_short_wave_multiplier`
    (keeps the local context tiny so elaboration finishes in milliseconds). -/
private lemma nonaxisym_assemble_bounds
    {n : ℕ} {ν l S_val W_L2 vz_L2 C_cwz C_art C1 C2 m q A d normArt normErr beta W_art_L2 aW_art_L2
     radWa radaWa : ℝ}
    (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hν : 0 < ν) (hl : 0 < l) (hS : 0 ≤ S_val)
    (hCcwz : 0 < C_cwz) (hCart : 0 < C_art) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hm_pos : 0 < m) (hm_ge_l : l ≤ m) (_hq_pos : 0 < q) (_hA_pos : 0 < A) (hd_pos : 0 < d)
    (hArt_nn : 0 ≤ normArt) (hErr_nn : 0 ≤ normErr) (hbeta_nn : 0 ≤ beta) (hvz_nn : 0 ≤ vz_L2)
    (hWart_le : W_art_L2 ≤ C_cwz * m ^ (-2 : ℝ) * (normArt + beta * normErr))
    (haWart_le : aW_art_L2 ≤ C_cwz * (l / (n : ℝ)) * m⁻¹ * (normArt + beta * normErr))
    (hW_rec : W_L2 ≤ W_art_L2 + beta * radWa)
    (hvz_rec : 2 * l * vz_L2 ≤ (normArt + beta * normErr) + aW_art_L2 + beta * radaWa)
    (hWa_le : radWa ≤ C1 * m⁻¹ * A ^ (-(3 / 2 : ℝ)))
    (haWa_le : radaWa ≤ C2 * min 1 (l ^ 2 / (n : ℝ) ^ 2) * A ^ (-(3 / 2 : ℝ)))
    (hComb_nq : normArt + beta * normErr ≤
      C_art * (ν⁻¹ * Real.sqrt (l / (n : ℝ)) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val)
    (hbeta_A32 : beta * A ^ (-(3 / 2 : ℝ)) ≤
      C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) *
        (ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val)
    (hm2_d : m ^ (-2 : ℝ) * Real.sqrt (l / (n : ℝ)) ≤ d)
    (hl_inv_d : l⁻¹ * Real.sqrt (l / (n : ℝ)) ≤ d⁻¹)
    (hdim1 : (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * m⁻¹ ≤ 8 * d)
    (hdim2 : (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l *
      (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2)) ≤ 8 * d⁻¹) :
    let C_na := (C_cwz + 1) * C_art + 8 * C_cwz * (C1 + C2)
    W_L2 ≤ C_na * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val ∧
    vz_L2 ≤ C_na * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
  intro C_na
  have hden_pos : 0 < l * ν ^ (-(1 / 2 : ℝ)) := mul_pos hl (Real.rpow_pos_of_pos hν _)
  constructor
  · have hpart1 : W_art_L2 ≤ C_cwz * C_art * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
      calc W_art_L2 ≤ C_cwz * m ^ (-2 : ℝ) * (normArt + beta * normErr) := hWart_le
        _ ≤ C_cwz * m ^ (-2 : ℝ) * (C_art * (ν⁻¹ * Real.sqrt (l / (n : ℝ)) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val) :=
            mul_le_mul_of_nonneg_left hComb_nq (by positivity)
        _ = C_cwz * C_art * (ν⁻¹ * (m ^ (-2 : ℝ) * Real.sqrt (l / (n : ℝ))) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by ring
        _ ≤ C_cwz * C_art * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
            have h1 := mul_le_mul_of_nonneg_left hm2_d (inv_nonneg.mpr hν.le)
            have h2 := div_le_div_of_nonneg_right h1 hden_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hS
    have hpart2 : beta * radWa ≤ 8 * C_cwz * C1 * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
      calc beta * radWa ≤ beta * (C1 * m⁻¹ * A ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hWa_le hbeta_nn
        _ = C1 * m⁻¹ * (beta * A ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ C1 * m⁻¹ * (C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) *
              (ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val) :=
            mul_le_mul_of_nonneg_left hbeta_A32 (by positivity)
        _ = C_cwz * C1 * (ν⁻¹ * ((m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * m⁻¹) /
              (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by ring
        _ ≤ C_cwz * C1 * (ν⁻¹ * (8 * d) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
            have h1 := mul_le_mul_of_nonneg_left hdim1 (inv_nonneg.mpr hν.le)
            have h2 := div_le_div_of_nonneg_right h1 hden_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hS
        _ = 8 * C_cwz * C1 * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by ring
    have hC2_nn : 0 ≤ 8 * C_cwz * C2 * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by positivity
    have hCart_nn : 0 ≤ C_art * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by positivity
    have hCna_eq : C_na * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val =
        C_cwz * C_art * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val +
        C_art * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val +
        8 * C_cwz * C1 * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val +
        8 * C_cwz * C2 * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by dsimp only [C_na]; ring
    linarith only [hW_rec, hpart1, hpart2, hC2_nn, hCart_nn, hCna_eq]
  · have hln_m_le1 : (l / (n : ℝ)) * m⁻¹ ≤ 1 := by
      have h1 : l / (n : ℝ) ≤ m := le_trans (div_le_self hl.le hn1) hm_ge_l
      calc (l / (n : ℝ)) * m⁻¹ ≤ m * m⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)
        _ = 1 := mul_inv_cancel₀ hm_pos.ne'
    have hart_tot : (normArt + beta * normErr) + aW_art_L2 ≤ (C_cwz + 1) * (normArt + beta * normErr) := by
      have h1 : aW_art_L2 ≤ C_cwz * (normArt + beta * normErr) := by
        have hrew : C_cwz * (l / (n : ℝ)) * m⁻¹ * (normArt + beta * normErr) =
            C_cwz * ((l / (n : ℝ)) * m⁻¹) * (normArt + beta * normErr) := by ring
        calc aW_art_L2 ≤ C_cwz * ((l / (n : ℝ)) * m⁻¹) * (normArt + beta * normErr) := by
              linarith only [haWart_le, hrew]
          _ ≤ C_cwz * 1 * (normArt + beta * normErr) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln_m_le1 hCcwz.le) (by positivity)
          _ = C_cwz * (normArt + beta * normErr) := by ring
      linarith only [h1]
    have hpart1 : l⁻¹ * ((normArt + beta * normErr) + aW_art_L2) ≤
        (C_cwz + 1) * C_art * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
      calc l⁻¹ * ((normArt + beta * normErr) + aW_art_L2)
          ≤ l⁻¹ * ((C_cwz + 1) * (C_art * (ν⁻¹ * Real.sqrt (l / (n : ℝ)) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val)) :=
            mul_le_mul_of_nonneg_left (le_trans hart_tot (mul_le_mul_of_nonneg_left hComb_nq (by positivity))) (inv_nonneg.mpr hl.le)
        _ = (C_cwz + 1) * C_art * (ν⁻¹ * (l⁻¹ * Real.sqrt (l / (n : ℝ))) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by ring
        _ ≤ (C_cwz + 1) * C_art * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
            have h1 := mul_le_mul_of_nonneg_left hl_inv_d (inv_nonneg.mpr hν.le)
            have h2 := div_le_div_of_nonneg_right h1 hden_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hS
    have hpart2 : l⁻¹ * (beta * radaWa) ≤ 8 * C_cwz * C2 * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
      calc l⁻¹ * (beta * radaWa)
          ≤ l⁻¹ * (beta * (C2 * min 1 (l ^ 2 / (n : ℝ) ^ 2) * A ^ (-(3 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haWa_le hbeta_nn) (inv_nonneg.mpr hl.le)
        _ = C2 * (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2)) * (beta * A ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ C2 * (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2)) *
              (C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) *
                (ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val) :=
            mul_le_mul_of_nonneg_left hbeta_A32 (by positivity)
        _ = C_cwz * C2 * (ν⁻¹ * ((m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l *
              (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2))) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by ring
        _ ≤ C_cwz * C2 * (ν⁻¹ * (8 * d⁻¹) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
            have h1 := mul_le_mul_of_nonneg_left hdim2 (inv_nonneg.mpr hν.le)
            have h2 := div_le_div_of_nonneg_right h1 hden_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hS
        _ = 8 * C_cwz * C2 * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by ring
    have hvz_le : vz_L2 ≤ l⁻¹ * ((normArt + beta * normErr) + aW_art_L2) + l⁻¹ * (beta * radaWa) := by
      have h1 : l * vz_L2 ≤ (normArt + beta * normErr) + aW_art_L2 + beta * radaWa := by
        have hnn := mul_nonneg hl.le hvz_nn
        linarith only [hvz_rec, hnn]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hl.le)
      rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul] at h2
      linarith only [h2]
    have hC1_nn : 0 ≤ 8 * C_cwz * C1 * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by positivity
    have hCna_eq : C_na * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val =
        (C_cwz + 1) * C_art * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val +
        8 * C_cwz * C1 * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val +
        8 * C_cwz * C2 * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by dsimp only [C_na]; ring
    linarith only [hvz_le, hpart1, hpart2, hC1_nn, hCna_eq]

set_option maxHeartbeats 800000 in
/-- **Section 4 final proof of (3.2) for `n ≥ 1`**:
    Combines Lemma 4.1 (`lemma_4_1_err`), Lemma 4.2 (`lemma_4_2_walldecay`), exact wall
    cancellation `U_a - W_{1,a} = 0` in (3.4), and the `q^{-7/24}` estimate across both
    `n ≥ l` and `n < l` (`l³ ≤ 9 q`)! -/
theorem nonaxisym_short_wave_multiplier (hCWZ : CWZGoelInputs) :
    ∃ C_na : ℝ, 0 < C_na ∧
      ∀ (n : ℕ) (ν l γ τ S_val W_L2 vz_L2 : ℝ),
        1 ≤ n → 0 < ν → 0 < l → 1 ≤ l / ν → l ^ 3 ≤ 9 * (l / ν) →
        0 ≤ γ → 0 ≤ S_val →
        NonAxisymRadialSystem hCWZ n ν l γ τ S_val W_L2 vz_L2 →
        W_L2 ≤ C_na * (ν⁻¹ * min (Real.sqrt l) 1 / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val ∧
        vz_L2 ≤ C_na * (ν⁻¹ * (min (Real.sqrt l) 1)⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
  obtain ⟨C1, C2, hC1_pos, hC2_pos, hWall42⟩ := lemma_4_2_walldecay hCWZ.C_cwz_pos hCWZ.c_exp_pos
  let C_art : ℝ := hCWZ.C_cwz + 10 * hCWZ.C_cwz ^ 3
  have hCart_pos : 0 < C_art := by have := hCWZ.C_cwz_pos; positivity
  let C_na : ℝ := (hCWZ.C_cwz + 1) * C_art + 8 * hCWZ.C_cwz * (C1 + C2)
  have hCna_pos : 0 < C_na := by have := hCWZ.C_cwz_pos; positivity
  refine ⟨C_na, hCna_pos, ?_⟩
  intro n ν l γ τ S_val W_L2 vz_L2 hn hν hl hq1 hl3 _hγ0 hS hsys
  have hCcwz_pos : 0 < hCWZ.C_cwz := hCWZ.C_cwz_pos
  set q := l / ν
  set m := (n : ℝ) + l
  set lam : ℂ := (1 + τ / l : ℝ) + Complex.I * (γ / q : ℝ)
  set Zstar := ((n : ℝ) * q) ^ (1 / 2 : ℝ) + (q ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)
  set A := (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) + q ^ (1 / 3 : ℝ) + m
  set d := min (Real.sqrt l) 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hm_ge_n : (n : ℝ) ≤ m := by dsimp only [m]; linarith
  have hm_ge_l : l ≤ m := by dsimp only [m]; linarith
  have hm_ge1 : 1 ≤ m := le_trans hn1 hm_ge_n
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
  have hd_pos : 0 < d := lt_min (Real.sqrt_pos.mpr hl) zero_lt_one
  have hZ_ge_nq : ((n : ℝ) * q) ^ (1 / 2 : ℝ) ≤ Zstar := le_add_of_nonneg_right (by positivity)
  have hZ_ge_q : q ^ (1 / 2 : ℝ) ≤ Zstar :=
    le_trans (Real.rpow_le_rpow hq_pos.le (by nlinarith) (by norm_num)) hZ_ge_nq
  have hZ_pos : 0 < Zstar := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hZ_ge_q
  have hA_ge_q13 : q ^ (1 / 3 : ℝ) ≤ A := by
    dsimp only [A]
    have : 0 ≤ (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) := by positivity
    linarith [hm_pos]
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hA_ge_q13
  obtain ⟨normArt, normErr, beta, Se, W, W_rem, W1, W1_rem, U, U_rem, vz, Wa, Ua, W_art_L2, aW_art_L2,
    hArt_nn, hErr_nn, hbeta_nn, hSe_nn, hWart_nn, haWart_nn, hWL2_nn, hvz_nn,
    hArt, hBeta, hSe, hErr, hWrem_sm, hWa_sm, hUa_sm, hWa1, h43, hODE,
    hW_split, hW1_split, hU_split, hWrem_L2, haWrem_L2, hUWrem_L2, hWart_le, haWart_le,
    hWL2_eq, hvzL2_eq, hvz_id, hint_Wrem, hint_Wa, hint_UWrem, hint_aWrem, hint_aWa, hint_vz⟩ := hsys
  obtain ⟨hW_rec, hvz_rec⟩ := nonaxisym_wall_cancel hl hbeta_nn hWrem_sm hWa_sm
    hW_split hW1_split hU_split hWrem_L2 haWrem_L2 hUWrem_L2 hWL2_eq hvzL2_eq hvz_id
    hint_Wrem hint_Wa hint_UWrem hint_aWrem hint_aWa hint_vz
  have hWa0 : Wa 0 = 0 := by
    let F : ℝ → ℂ := fun r =>
      (r : ℂ) ^ 2 * deriv (deriv Wa) r +
      (r : ℂ) * deriv Wa r -
      (2 * (r : ℂ) ^ 3 * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r -
      (((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) * Wa r) -
      (r : ℂ) ^ 2 * Ua r
    have hF0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, F r = 0 := by
      intro r hr
      have hode := hODE r hr
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
      have hden : ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) ≠ 0 := by
        rw [show ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) =
          (((n : ℝ) ^ 2 + r ^ 2 * l ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hmul := congr_arg (fun z : ℂ => (r : ℂ) ^ 2 * z) hode
      dsimp only [F]
      have h1 : (r : ℂ) ^ 2 * (deriv (deriv Wa) r +
          (1 / (r : ℂ) - 2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r -
          ((n : ℂ) ^ 2 / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) * Wa r) =
        (r : ℂ) ^ 2 * deriv (deriv Wa) r + (r : ℂ) * deriv Wa r -
        (2 * (r : ℂ) ^ 3 * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) * deriv Wa r -
        ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2) * Wa r := by
        field_simp [hr0, hden]; ring
      rw [h1] at hmul
      exact sub_eq_zero.mpr hmul
    have hF_cont : ContinuousAt F 0 := by
      have hWa' : Continuous (deriv Wa) := (contDiff_infty_iff_deriv.mp hWa_sm).2.continuous
      have hWa'' : Continuous (deriv (deriv Wa)) :=
        (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hWa_sm).2).2.continuous
      have hden0 : ((n : ℂ) ^ 2 + ((0 : ℝ) : ℂ) ^ 2 * (l : ℂ) ^ 2) ≠ 0 := by
        simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
      have hdiv : ContinuousAt (fun r : ℝ =>
          2 * (r : ℂ) ^ 3 * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hden0
      dsimp only [F]
      exact ((((Continuous.continuousAt (by fun_prop)).add (Continuous.continuousAt (by fun_prop))).sub
        (hdiv.mul hWa'.continuousAt)).sub
        ((Continuous.continuousAt (by fun_prop)).mul hWa_sm.continuous.continuousAt)).sub
        (Continuous.continuousAt (by fun_prop))
    have hF_val : F 0 = 0 := by
      have hlim : Filter.Tendsto (fun k : ℕ => F (1 / ((k : ℝ) + 2))) Filter.atTop (nhds (F 0)) := by
        refine hF_cont.tendsto.comp ?_
        exact tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hzero : ∀ k : ℕ, F (1 / ((k : ℝ) + 2)) = 0 := fun k =>
        hF0 _ ⟨by positivity, by
          rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]⟩
      simp_rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hF0_eq : F 0 = -((n : ℂ) ^ 2 * Wa 0) := by
      dsimp only [F]; simp
    rw [hF0_eq, neg_eq_zero, mul_eq_zero] at hF_val
    rcases hF_val with hn0 | hW0
    · exfalso; exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)) hn0
    · exact hW0
  -- Step 1: Apply Lemma 4.1 (`lemma_4_1_err`)
  obtain ⟨_, hComb⟩ := lemma_4_1_err hCWZ.C_cwz_pos hn hν hl hq1 hl3 hS
    hbeta_nn hSe_nn hArt_nn hErr_nn hArt hBeta hSe hErr
  -- Step 2: Apply Lemma 4.2 (`hWall42`)
  obtain ⟨hW42_1, hW42_2⟩ := hWall42 n l A Wa Ua hn hl hA_pos hWa_sm hUa_sm hWa0 hWa1 h43 hODE
  -- Key identity: `S / (ν * (n * q)^{1/2}) = (ν⁻¹ * √(l / n) / (l * ν^{-1/2})) * S`!
  have hfac_art : (ν * ((n : ℝ) * q) ^ (1 / 2 : ℝ))⁻¹ =
      (ν⁻¹ * Real.sqrt (l / (n : ℝ)) / (l * ν ^ (-(1 / 2 : ℝ)))) := by
    have hq_eq : q = l / ν := rfl
    rw [hq_eq, Real.sqrt_eq_rpow, Real.mul_rpow hn_pos.le (by positivity),
        Real.div_rpow hl.le hν.le, Real.div_rpow hl.le hn_pos.le,
        Real.rpow_neg hν.le]
    have hl_div : l ^ (1 / 2 : ℝ) / l = (l ^ (1 / 2 : ℝ))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one l, ← Real.rpow_add hl, ← Real.rpow_neg hl.le]; norm_num
    have h1 : (ν ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
    have h2 : (l ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    have h3 : ((n : ℝ) ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc (ν * ((n : ℝ) ^ (1 / 2 : ℝ) * (l ^ (1 / 2 : ℝ) / ν ^ (1 / 2 : ℝ))))⁻¹
        = ν⁻¹ * (l ^ (1 / 2 : ℝ))⁻¹ / ((n : ℝ) ^ (1 / 2 : ℝ) * (ν ^ (1 / 2 : ℝ))⁻¹) := by
          field_simp [hν.ne', h1, h2, h3]
      _ = ν⁻¹ * (l ^ (1 / 2 : ℝ) / l) / ((n : ℝ) ^ (1 / 2 : ℝ) * (ν ^ (1 / 2 : ℝ))⁻¹) := by rw [hl_div]
      _ = ν⁻¹ * (l ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) / (l * (ν ^ (1 / 2 : ℝ))⁻¹) := by
          field_simp [hν.ne', hl.ne', h1, h2, h3]
  have hComb_nq : normArt + beta * normErr ≤
      C_art * (ν⁻¹ * Real.sqrt (l / (n : ℝ)) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
    have hinv : (ν * Zstar)⁻¹ ≤ (ν * ((n : ℝ) * q) ^ (1 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (mul_pos hν (Real.rpow_pos_of_pos (mul_pos hn_pos hq_pos) _))
        (mul_le_mul_of_nonneg_left hZ_ge_nq hν.le)
    rw [div_eq_mul_inv] at hComb
    calc normArt + beta * normErr ≤ C_art * S_val * (ν * Zstar)⁻¹ := hComb
      _ ≤ C_art * S_val * (ν * ((n : ℝ) * q) ^ (1 / 2 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = C_art * (ν⁻¹ * Real.sqrt (l / (n : ℝ)) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by rw [hfac_art]; ring
  -- Step 3: Bound the artificial part for `W` and `v_z`
  have hm2_d : m ^ (-2 : ℝ) * Real.sqrt (l / (n : ℝ)) ≤ d := by
    have hrt_le : Real.sqrt (l / (n : ℝ)) ≤ Real.sqrt l :=
      Real.sqrt_le_sqrt (div_le_self hl.le hn1)
    rw [Real.rpow_neg hm_pos.le]
    refine le_min ?_ ?_
    · have hm2_ge1 : (1 : ℝ) ≤ m ^ (2 : ℝ) := Real.one_le_rpow hm_ge1 (by norm_num)
      have hinv1 : (m ^ (2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm2_ge1
      calc (m ^ (2 : ℝ))⁻¹ * Real.sqrt (l / (n : ℝ)) ≤ 1 * Real.sqrt l :=
            mul_le_mul hinv1 hrt_le (Real.sqrt_nonneg _) zero_le_one
        _ = Real.sqrt l := one_mul _
    · have hm2_ge : m ^ (2 : ℝ) ≥ Real.sqrt l := by
        by_cases hl1 : l ≤ 1
        · have h1 : Real.sqrt l ≤ 1 := Real.sqrt_le_one.mpr hl1
          have h2 : (1 : ℝ) ≤ m ^ (2 : ℝ) := Real.one_le_rpow hm_ge1 (by norm_num)
          linarith
        · push Not at hl1
          have h1 : Real.sqrt l ≤ l := by
            have : (Real.sqrt l) ^ 2 ≤ l ^ 2 := by rw [Real.sq_sqrt hl.le]; nlinarith
            nlinarith [Real.sqrt_nonneg l]
          have h2 : l ≤ m ^ (2 : ℝ) := by
            rw [show m ^ (2 : ℝ) = m ^ (2 : ℕ) by norm_num]; nlinarith
          linarith
      calc (m ^ (2 : ℝ))⁻¹ * Real.sqrt (l / (n : ℝ)) ≤ (m ^ (2 : ℝ))⁻¹ * Real.sqrt l :=
            mul_le_mul_of_nonneg_left hrt_le (by positivity)
        _ ≤ (m ^ (2 : ℝ))⁻¹ * m ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hm2_ge (by positivity)
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hm_pos _).ne'
  have hl_inv_d : l⁻¹ * Real.sqrt (l / (n : ℝ)) ≤ d⁻¹ := by
    have hrt_le : Real.sqrt (l / (n : ℝ)) ≤ Real.sqrt l := Real.sqrt_le_sqrt (div_le_self hl.le hn1)
    have h1 : l⁻¹ * Real.sqrt l = (Real.sqrt l)⁻¹ := by
      have hsq : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl.le
      have hpos := Real.sqrt_pos.mpr hl
      apply mul_left_cancel₀ hpos.ne'
      rw [mul_inv_cancel₀ hpos.ne']
      calc Real.sqrt l * (l⁻¹ * Real.sqrt l) = (Real.sqrt l * Real.sqrt l) * l⁻¹ := by ring
        _ = l * l⁻¹ := by rw [hsq]
        _ = 1 := mul_inv_cancel₀ hl.ne'
    have h2 : (Real.sqrt l)⁻¹ ≤ d⁻¹ := inv_anti₀ hd_pos (min_le_left _ _)
    calc l⁻¹ * Real.sqrt (l / (n : ℝ)) ≤ l⁻¹ * Real.sqrt l := mul_le_mul_of_nonneg_left hrt_le (inv_nonneg.mpr hl.le)
      _ = (Real.sqrt l)⁻¹ := h1
      _ ≤ d⁻¹ := h2
  -- Step 4: Bound `beta * A^{-3/2}`:
  -- `beta * A^{-3/2} ≤ C_cwz * (m^{5/4} / n) * q^{-7/24} * (ν⁻¹ * √l / (l * ν^{-1/2})) * S_val`!
  have hbeta_A32 : beta * A ^ (-(3 / 2 : ℝ)) ≤
      hCWZ.C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) *
        (ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
    have hA_comb : A * A ^ (-(3 / 2 : ℝ)) = A ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA_pos]; norm_num
    have hA_le : A ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(1 / 6 : ℝ)) := by
      rw [Real.rpow_neg hA_pos.le, Real.rpow_neg hq_pos.le]
      have h1 : q ^ (1 / 6 : ℝ) = (q ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      rw [h1]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq_pos _) _)
        (Real.rpow_le_rpow (by positivity) hA_ge_q13 (by norm_num))
    have hZ_le : (Zstar ^ (3 / 4 : ℝ))⁻¹ ≤ q ^ (-(3 / 8 : ℝ)) := by
      rw [Real.rpow_neg hq_pos.le]
      have h1 : q ^ (3 / 8 : ℝ) = (q ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul hq_pos.le]; norm_num
      rw [h1]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq_pos _) _)
        (Real.rpow_le_rpow (by positivity) hZ_ge_q (by norm_num))
    have hq_exp : q ^ (-(1 / 6 : ℝ)) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ)) =
        q ^ (-(7 / 24 : ℝ)) * q ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; norm_num
    have hq_m12 : ν⁻¹ * q ^ (-(1 / 2 : ℝ)) = ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ))) := by
      have hq_eq : q = l / ν := rfl
      rw [hq_eq, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), Real.div_rpow hl.le hν.le,
          Real.rpow_neg hν.le]
      have hl_div : l ^ (1 / 2 : ℝ) / l = (l ^ (1 / 2 : ℝ))⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one l, ← Real.rpow_add hl, ← Real.rpow_neg hl.le]; norm_num
      have h1 : (ν ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
      have h2 : (l ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
      calc ν⁻¹ * (l ^ (1 / 2 : ℝ) / ν ^ (1 / 2 : ℝ))⁻¹
          = ν⁻¹ * (l ^ (1 / 2 : ℝ))⁻¹ / (ν ^ (1 / 2 : ℝ))⁻¹ := by field_simp [hν.ne', h1, h2]
        _ = ν⁻¹ * (l ^ (1 / 2 : ℝ) / l) / (ν ^ (1 / 2 : ℝ))⁻¹ := by rw [hl_div]
        _ = ν⁻¹ * l ^ (1 / 2 : ℝ) / (l * (ν ^ (1 / 2 : ℝ))⁻¹) := by field_simp [hν.ne', hl.ne', h1, h2]
    have h1 := mul_le_mul_of_nonneg_right hBeta (Real.rpow_nonneg hA_pos.le (-(3 / 2 : ℝ)))
    have hq_inv : (q ^ (1 / 4 : ℝ))⁻¹ = q ^ (-(1 / 4 : ℝ)) := (Real.rpow_neg hq_pos.le _).symm
    calc beta * A ^ (-(3 / 2 : ℝ))
        ≤ hCWZ.C_cwz * (A * A ^ (-(3 / 2 : ℝ))) * m ^ (5 / 4 : ℝ) * S_val *
            (ν⁻¹ * (n : ℝ)⁻¹ * (q ^ (1 / 4 : ℝ))⁻¹ * (Zstar ^ (3 / 4 : ℝ))⁻¹) := by
          refine le_trans h1 (le_of_eq ?_)
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring
      _ ≤ hCWZ.C_cwz * q ^ (-(1 / 6 : ℝ)) * m ^ (5 / 4 : ℝ) * S_val *
            (ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ))) := by
          rw [hA_comb, hq_inv]
          have hp1 : hCWZ.C_cwz * A ^ (-(1 / 2 : ℝ)) * m ^ (5 / 4 : ℝ) * S_val ≤
              hCWZ.C_cwz * q ^ (-(1 / 6 : ℝ)) * m ^ (5 / 4 : ℝ) * S_val := by
            have := mul_le_mul_of_nonneg_left hA_le hCWZ.C_cwz_pos.le
            have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ m ^ (5 / 4 : ℝ) * S_val)
            linarith
          have hp2 : ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * (Zstar ^ (3 / 4 : ℝ))⁻¹ ≤
              ν⁻¹ * (n : ℝ)⁻¹ * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hZ_le (by positivity)
          exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = hCWZ.C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) *
            (q ^ (-(1 / 6 : ℝ)) * q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 8 : ℝ))) * ν⁻¹ * S_val := by
          rw [div_eq_mul_inv]; ring
      _ = hCWZ.C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) *
            (ν⁻¹ * q ^ (-(1 / 2 : ℝ))) * S_val := by rw [hq_exp]; ring
      _ = hCWZ.C_cwz * (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) *
            (ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by rw [hq_m12]
  -- Step 5: Check the two dimensionless factors in both regimes `n ≥ l` and `n < l`!
  have hdim_factors :
      (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * m⁻¹ ≤ 8 * d ∧
      (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2)) ≤ 8 * d⁻¹ := by
    have hq_m724_le1 : q ^ (-(7 / 24 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hq_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
    by_cases hln : l ≤ (n : ℝ)
    · -- `n ≥ l`: `m ≤ 2 n`
      have hm_le2n : m ≤ 2 * (n : ℝ) := by dsimp only [m]; linarith
      have h2_54 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
        have : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at this; exact this
      have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      constructor
      · -- `m^{1/4} / n * √l ≤ 2 * √l * n^{-3/4} ≤ 2 * d`
        have hm14 : m ^ (5 / 4 : ℝ) * m⁻¹ = m ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_neg_one m, ← Real.rpow_add hm_pos]; norm_num
        have hm14_le : m ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          calc m ^ (1 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hm_pos.le hm_le2n (by norm_num)
            _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hn_pos.le
            _ ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
        have hn_m34 : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) * Real.sqrt l ≤ d := by
          have hpow : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
          rw [hpow]
          refine le_min ?_ ?_
          · have hn_le1 : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg hn_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
            calc (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt l ≤ 1 * Real.sqrt l :=
                  mul_le_mul_of_nonneg_right hn_le1 (Real.sqrt_nonneg _)
              _ = Real.sqrt l := one_mul _
          · have h1 : Real.sqrt l ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow]
              have hle1 : l ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hl.le hln (by norm_num)
              have hle2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
              linarith
            calc (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt l ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
        calc (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * m⁻¹
            = (m ^ (5 / 4 : ℝ) * m⁻¹) / (n : ℝ) * Real.sqrt l * q ^ (-(7 / 24 : ℝ)) := by ring
          _ ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) * Real.sqrt l * 1 := by
              rw [hm14]
              refine mul_le_mul ?_ hq_m724_le1 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm14_le hn_pos.le) (Real.sqrt_nonneg _)
          _ = 2 * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) * Real.sqrt l) := by ring
          _ ≤ 2 * d := by linarith
          _ ≤ 8 * d := by linarith
      · -- `m^{5/4}/n * √l * (l / n²) ≤ 4 * l^{3/2} * n^{-7/4} ≤ 4 * d⁻¹`
        have hm54_le : m ^ (5 / 4 : ℝ) ≤ 4 * (n : ℝ) ^ (5 / 4 : ℝ) := by
          calc m ^ (5 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow hm_pos.le hm_le2n (by norm_num)
            _ = (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := Real.mul_rpow (by norm_num) hn_pos.le
            _ ≤ 4 * (n : ℝ) ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_54 (by positivity)
        have hmin_le : min 1 (l ^ 2 / (n : ℝ) ^ 2) ≤ l ^ 2 / (n : ℝ) ^ 2 := min_le_right _ _
        have hprod_le1 : ((n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ)) * Real.sqrt l * (l⁻¹ * (l ^ 2 / (n : ℝ) ^ 2)) ≤ 1 := by
          have hl_rt : Real.sqrt l * (l⁻¹ * l ^ 2) = l ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have h1 : l⁻¹ * l ^ (2 : ℕ) = l := by field_simp [hl.ne']
            rw [h1]
            conv_lhs => arg 2; rw [← Real.rpow_one l]
            rw [← Real.rpow_add hl]; norm_num
          have hn_pow : (n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_natCast (n : ℝ) 2,
                ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
          have hstep : ((n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ)) * Real.sqrt l * (l⁻¹ * (l ^ 2 / (n : ℝ) ^ 2)) =
              (n : ℝ) ^ (-(7 / 4 : ℝ)) * l ^ (3 / 2 : ℝ) := by
            rw [← hl_rt, ← hn_pow]; ring
          rw [hstep]
          have h1 : l ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hl.le hln (by norm_num)
          have h2 : (n : ℝ) ^ (-(7 / 4 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h3 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg hn_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
          calc (n : ℝ) ^ (-(7 / 4 : ℝ)) * l ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (-(7 / 4 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := h2
            _ ≤ 1 := h3
        have hd_inv_ge1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd_pos).mpr (min_le_right _ _)
        calc (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2))
            ≤ (4 * (n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ)) * 1 * Real.sqrt l * (l⁻¹ * (l ^ 2 / (n : ℝ) ^ 2)) := by
              have hmin_nn : 0 ≤ min (1 : ℝ) (l ^ 2 / (n : ℝ) ^ 2) := le_min zero_le_one (by positivity)
              have hp1 := mul_le_mul (div_le_div_of_nonneg_right hm54_le hn_pos.le) hq_m724_le1 (by positivity) (by positivity)
              have hp2 := mul_le_mul_of_nonneg_right hp1 (Real.sqrt_nonneg l)
              exact mul_le_mul hp2 (mul_le_mul_of_nonneg_left hmin_le (inv_nonneg.mpr hl.le)) (mul_nonneg (inv_nonneg.mpr hl.le) hmin_nn) (by positivity)
          _ = 4 * (((n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ)) * Real.sqrt l * (l⁻¹ * (l ^ 2 / (n : ℝ) ^ 2))) := by ring
          _ ≤ 4 * 1 := by linarith
          _ ≤ 8 * d⁻¹ := by linarith
    · -- `n < l`: `1 < l`, so `d = 1`, `d⁻¹ = 1`, `m < 2 l`, and `l^{3/4} q^{-7/24} ≤ 2`!
      push Not at hln
      have hl_gt1 : 1 < l := lt_of_le_of_lt hn1 hln
      have hd_eq1 : d = 1 := min_eq_right (Real.one_le_sqrt.mpr hl_gt1.le)
      have hm_le2l : m ≤ 2 * l := by dsimp only [m]; linarith
      have hl34_q : l ^ (3 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ)) ≤ 2 := by
        have h1 : l ^ (3 : ℝ) ≤ 9 * q := by simpa [Real.rpow_ofNat] using hl3
        have h2 : l ^ (3 / 4 : ℝ) = (l ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hl.le]; norm_num
        have h9 : (9 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          have h94 : ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 9 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hnn : 0 ≤ (9 : ℝ) ^ (1 / 4 : ℝ) := by positivity
          have hx2 : ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ 4 := by
            have hsq : (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = 9 := by
              linarith [show (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = ((9 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) by ring]
            nlinarith [sq_nonneg (((9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2)]
          nlinarith [sq_nonneg ((9 : ℝ) ^ (1 / 4 : ℝ))]
        have hq_exp : q ^ (1 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ)) ≤ 1 := by
          rw [← Real.rpow_add hq_pos]
          have : (1 / 4 : ℝ) + -(7 / 24) = -(1 / 24 : ℝ) := by norm_num
          rw [this, Real.rpow_neg hq_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by norm_num))
        rw [h2]
        calc (l ^ (3 : ℝ)) ^ (1 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ))
            ≤ (9 * q) ^ (1 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) (by positivity)
          _ = (9 : ℝ) ^ (1 / 4 : ℝ) * (q ^ (1 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ))) := by
              rw [Real.mul_rpow (by norm_num) hq_pos.le]; ring
          _ ≤ 2 * 1 := mul_le_mul h9 hq_exp (by positivity) (by norm_num)
          _ = 2 := mul_one _
      have h2_54 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
        have : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at this; exact this
      have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      rw [hd_eq1, inv_one]
      constructor
      · have hm14 : m ^ (5 / 4 : ℝ) * m⁻¹ = m ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_neg_one m, ← Real.rpow_add hm_pos]; norm_num
        have hm14_le : m ^ (1 / 4 : ℝ) ≤ 2 * l ^ (1 / 4 : ℝ) := by
          calc m ^ (1 / 4 : ℝ) ≤ (2 * l) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hm_pos.le hm_le2l (by norm_num)
            _ = (2 : ℝ) ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hl.le
            _ ≤ 2 * l ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
        have hl_comb : l ^ (1 / 4 : ℝ) * Real.sqrt l = l ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hl]; norm_num
        calc (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * m⁻¹
            = (m ^ (5 / 4 : ℝ) * m⁻¹) / (n : ℝ) * Real.sqrt l * q ^ (-(7 / 24 : ℝ)) := by ring
          _ ≤ (2 * l ^ (1 / 4 : ℝ)) / 1 * Real.sqrt l * q ^ (-(7 / 24 : ℝ)) := by
              rw [hm14]
              have hd := div_le_div₀ (by positivity) hm14_le zero_lt_one hn1
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by positivity)
          _ = 2 * (l ^ (1 / 4 : ℝ) * Real.sqrt l) * q ^ (-(7 / 24 : ℝ)) := by ring
          _ = 2 * (l ^ (3 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ))) := by rw [hl_comb]; ring
          _ ≤ 2 * 2 := by linarith
          _ ≤ 8 * 1 := by norm_num
      · have hm54_le : m ^ (5 / 4 : ℝ) ≤ 4 * l ^ (5 / 4 : ℝ) := by
          calc m ^ (5 / 4 : ℝ) ≤ (2 * l) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow hm_pos.le hm_le2l (by norm_num)
            _ = (2 : ℝ) ^ (5 / 4 : ℝ) * l ^ (5 / 4 : ℝ) := Real.mul_rpow (by norm_num) hl.le
            _ ≤ 4 * l ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_54 (by positivity)
        have hl_comb : l ^ (5 / 4 : ℝ) * Real.sqrt l * l⁻¹ = l ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one l, ← Real.rpow_add hl, ← Real.rpow_add hl]; norm_num
        calc (m ^ (5 / 4 : ℝ) / (n : ℝ)) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * (l⁻¹ * min 1 (l ^ 2 / (n : ℝ) ^ 2))
            ≤ (4 * l ^ (5 / 4 : ℝ) / 1) * q ^ (-(7 / 24 : ℝ)) * Real.sqrt l * (l⁻¹ * 1) := by
              have hd := div_le_div₀ (by positivity) hm54_le zero_lt_one hn1
              have hmin := min_le_left (1 : ℝ) (l ^ 2 / (n : ℝ) ^ 2)
              have hmin_nn : 0 ≤ min (1 : ℝ) (l ^ 2 / (n : ℝ) ^ 2) := le_min zero_le_one (by positivity)
              have hp1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ q ^ (-(7 / 24 : ℝ)))) (Real.sqrt_nonneg l)
              exact mul_le_mul hp1 (mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hl.le)) (mul_nonneg (inv_nonneg.mpr hl.le) hmin_nn) (by positivity)
          _ = 4 * (l ^ (5 / 4 : ℝ) * Real.sqrt l * l⁻¹) * q ^ (-(7 / 24 : ℝ)) := by ring
          _ = 4 * (l ^ (3 / 4 : ℝ) * q ^ (-(7 / 24 : ℝ))) := by rw [hl_comb]; ring
          _ ≤ 4 * 2 := by linarith
          _ = 8 * 1 := by ring
  -- Step 6: Assemble `W_L2` and `vz_L2` bounds via `nonaxisym_assemble_bounds`!
  have hWa_le : radL2 Wa ≤ C1 * m⁻¹ * A ^ (-(3 / 2 : ℝ)) := by
    have hrad_d_nn : 0 ≤ radL2 (deriv Wa) := Real.sqrt_nonneg _
    have h1 : m * radL2 Wa ≤ C1 * A ^ (-(3 / 2 : ℝ)) := by linarith only [hW42_1, hrad_d_nn]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at h2
    have h3 : m⁻¹ * (C1 * A ^ (-(3 / 2 : ℝ))) = C1 * m⁻¹ * A ^ (-(3 / 2 : ℝ)) := by ring
    linarith only [h2, h3]
  exact nonaxisym_assemble_bounds hn1 hν hl hS hCcwz_pos hCart_pos hC1_pos hC2_pos
    hm_pos hm_ge_l hq_pos hA_pos hd_pos hArt_nn hErr_nn hbeta_nn hvz_nn
    hWart_le haWart_le hW_rec hvz_rec hWa_le hW42_2 hComb_nq hbeta_A32
    hm2_d hl_inv_d hdim_factors.1 hdim_factors.2

end PipePeakGrowth
