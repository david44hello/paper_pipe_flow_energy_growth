-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Short-Wave Parameters, Goel Spectral Margin Check, and Axisymmetric (`n = 0`) Bound

Proves:
- `cube_le_nine_q`: in the box (2.6) (`ℓ ≤ 3 ν^{-1/2}`), `ℓ³ ≤ 9 q` for `q = ℓ / ν`.
- `goel_margin_conditions`: for large `K` and small `ν_*`, `ℓ ≥ K ν` and `ℓ ≤ 3 ν^{-1/2}`
  satisfy all three Goel smallness conditions and `γ ν ≤ c_* √(ν ℓ / (2π))`.
- `axisym_short_wave_multiplier`: for `n = 0`, `q ≥ 1`, `ℓ³ ≤ 9 q`, `0 ≤ γ ≤ q / 4`,
  both `‖λ‖ ≤ 2` and `‖λ‖ > 2` give `Ω₁ ≤ C ν⁻¹ q^{-1/2} S`, yielding (3.2) for `n = 0`.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

/-- In the box (2.6) (`0 ≤ ℓ ≤ 3 ν^{-1/2}`), with `q = ℓ / ν`, we have `ℓ³ ≤ 9 q`. -/
theorem cube_le_nine_q {l ν : ℝ} (hν : 0 < ν) (hl : 0 ≤ l)
    (hbox : l ≤ 3 * ν ^ (-(1 / 2 : ℝ))) :
    l ^ 3 ≤ 9 * (l / ν) := by
  have hsq : l ^ 2 ≤ 9 * ν⁻¹ := by
    have hrt : (ν ^ (-(1 / 2 : ℝ))) ^ 2 = ν⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num; rw [Real.rpow_neg_one]
    calc l ^ 2 ≤ (3 * ν ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
      _ = 9 * ν⁻¹ := by rw [mul_pow, hrt]; ring
  calc l ^ 3 = l * l ^ 2 := by ring
    _ ≤ l * (9 * ν⁻¹) := mul_le_mul_of_nonneg_left hsq hl
    _ = 9 * (l / ν) := by rw [div_eq_mul_inv]; ring

/-- Choosing `K` large and `ν_*` small ensures all Goel/CWZ smallness conditions and the
    spectral margin `γ ν ≤ c_* √(ν ℓ / (2π))` hold throughout the short-wave box. -/
theorem goel_margin_conditions (hCWZ : CWZGoelInputs) (γ_max : ℝ) (hγ_pos : 0 < γ_max) :
    ∃ K νStar γ : ℝ, 1 ≤ K ∧ hCWZ.K0 ≤ K ∧ 0 < νStar ∧ νStar ≤ 1 ∧ 0 < γ ∧ γ ≤ γ_max ∧
      ∀ (ν l : ℝ), 0 < ν → ν ≤ νStar → K * ν ≤ l → l ≤ 3 * ν ^ (-(1 / 2 : ℝ)) →
        hCWZ.K0 ≤ l / ν ∧
        ν / min l 1 ≤ hCWZ.nu0 ∧
        ν ≤ hCWZ.C1 * min l 1 ∧
        ν * l ≤ hCWZ.C2 ∧
        ν ≤ hCWZ.C3 * l ∧
        γ * ν ≤ hCWZ.cStar * Real.sqrt (ν * l / (2 * Real.pi)) ∧
        γ ≤ (l / ν) / 4 := by
  let K : ℝ := max 4 (max hCWZ.K0 (max hCWZ.nu0⁻¹ (max hCWZ.C1⁻¹ hCWZ.C3⁻¹)))
  have hK1 : 1 ≤ K := le_trans (by norm_num) (le_max_left _ _)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hKK0 : hCWZ.K0 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKnu0 : hCWZ.nu0⁻¹ ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hKC1 : hCWZ.C1⁻¹ ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hKC3 : hCWZ.C3⁻¹ ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let νStar : ℝ := min 1 (min hCWZ.nu0 (min hCWZ.C1 ((hCWZ.C2 / 3) ^ 2)))
  have hνStar_pos : 0 < νStar := by
    have := hCWZ.nu0_pos; have := hCWZ.C1_pos; have := hCWZ.C2_pos
    exact lt_min zero_lt_one (lt_min hCWZ.nu0_pos (lt_min hCWZ.C1_pos (by positivity)))
  have hνStar_le1 : νStar ≤ 1 := min_le_left _ _
  let γ : ℝ := min γ_max (min 1 (hCWZ.cStar * Real.sqrt (K / (2 * Real.pi))))
  have hγ_pos' : 0 < γ := by
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    exact lt_min hγ_pos (lt_min zero_lt_one (mul_pos hCWZ.cStar_pos (Real.sqrt_pos.mpr (by positivity))))
  refine ⟨K, νStar, γ, hK1, hKK0, hνStar_pos, hνStar_le1, hγ_pos', min_le_left _ _, ?_⟩
  intro ν l hν hν_le hl_lo hl_hi
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hl_pos : 0 < l := lt_of_lt_of_le (mul_pos hK_pos hν) hl_lo
  have hq_ge_K : K ≤ l / ν := (le_div_iff₀ hν).mpr hl_lo
  have hK0_le : hCWZ.K0 ≤ l / ν := le_trans hKK0 hq_ge_K
  have hν_le_nu0 : ν ≤ hCWZ.nu0 := le_trans hν_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hν_le_C1 : ν ≤ hCWZ.C1 := le_trans hν_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hν_le_C2 : ν ≤ (hCWZ.C2 / 3) ^ 2 :=
    le_trans hν_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hnu_min_nu0 : ν / min l 1 ≤ hCWZ.nu0 := by
    have hmin_pos : 0 < min l 1 := lt_min hl_pos zero_lt_one
    rw [div_le_iff₀ hmin_pos]
    rcases le_total l 1 with hl1 | h1l
    · rw [min_eq_left hl1]
      have h1 : hCWZ.nu0⁻¹ * ν ≤ l := le_trans (mul_le_mul_of_nonneg_right hKnu0 hν.le) hl_lo
      have h2 := mul_le_mul_of_nonneg_left h1 hCWZ.nu0_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hCWZ.nu0_pos.ne', one_mul] at h2
      linarith
    · rw [min_eq_right h1l]; linarith
  have hnu_C1 : ν ≤ hCWZ.C1 * min l 1 := by
    rcases le_total l 1 with hl1 | h1l
    · rw [min_eq_left hl1]
      have h1 : hCWZ.C1⁻¹ * ν ≤ l := le_trans (mul_le_mul_of_nonneg_right hKC1 hν.le) hl_lo
      have h2 := mul_le_mul_of_nonneg_left h1 hCWZ.C1_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hCWZ.C1_pos.ne', one_mul] at h2
      linarith
    · rw [min_eq_right h1l]; linarith
  have hnu_l_C2 : ν * l ≤ hCWZ.C2 := by
    have hrt : Real.sqrt ν ≤ hCWZ.C2 / 3 := by
      calc Real.sqrt ν ≤ Real.sqrt ((hCWZ.C2 / 3) ^ 2) := Real.sqrt_le_sqrt hν_le_C2
        _ = hCWZ.C2 / 3 := Real.sqrt_sq (by linarith [hCWZ.C2_pos])
    have hmul : ν * ν ^ (-(1 / 2 : ℝ)) = Real.sqrt ν := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one ν]
      rw [← Real.rpow_add hν]; norm_num
    calc ν * l ≤ ν * (3 * ν ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hl_hi hν.le
      _ = 3 * (ν * ν ^ (-(1 / 2 : ℝ))) := by ring
      _ = 3 * Real.sqrt ν := by rw [hmul]
      _ ≤ 3 * (hCWZ.C2 / 3) := by linarith
      _ = hCWZ.C2 := by ring
  have hnu_C3 : ν ≤ hCWZ.C3 * l := by
    have h1 : hCWZ.C3⁻¹ * ν ≤ l := le_trans (mul_le_mul_of_nonneg_right hKC3 hν.le) hl_lo
    have h2 := mul_le_mul_of_nonneg_left h1 hCWZ.C3_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hCWZ.C3_pos.ne', one_mul] at h2
    linarith
  have hγ_margin : γ * ν ≤ hCWZ.cStar * Real.sqrt (ν * l / (2 * Real.pi)) := by
    have hγ_le_c : γ ≤ hCWZ.cStar * Real.sqrt (K / (2 * Real.pi)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hrt_le : ν * Real.sqrt (K / (2 * Real.pi)) ≤ Real.sqrt (ν * l / (2 * Real.pi)) := by
      conv_lhs => rw [← Real.sqrt_sq hν.le, ← Real.sqrt_mul (sq_nonneg ν)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ν ^ 2 * K ≤ ν * l := by nlinarith
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hpi]
      exact h1
    calc γ * ν ≤ (hCWZ.cStar * Real.sqrt (K / (2 * Real.pi))) * ν := mul_le_mul_of_nonneg_right hγ_le_c hν.le
      _ = hCWZ.cStar * (ν * Real.sqrt (K / (2 * Real.pi))) := by ring
      _ ≤ hCWZ.cStar * Real.sqrt (ν * l / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hrt_le hCWZ.cStar_pos.le
  have hγ_q : γ ≤ (l / ν) / 4 := by
    have hγ_le1 : γ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  exact ⟨hK0_le, hnu_min_nu0, hnu_C1, hnu_l_C2, hnu_C3, hγ_margin, hγ_q⟩

/-- **Section 3.1 (Angular order `n = 0`)**:
    In both regimes `‖λ‖ ≤ 2` and `‖λ‖ > 2`, any solution of `AxisymRadialSystem` satisfies
    `vr ≤ C * ν⁻¹ * q^{-1/2} * (1 + l²)⁻¹ * S_val` and
    `vz ≤ C * ν⁻¹ * q^{-1/2} * l⁻¹ * (1 + l²)^{-1/2} * S_val`.
    Consequently, multiplying by `S = C_source * l * (C_s / √ν) X` yields eq. (3.2) for `n = 0`! -/
theorem axisym_short_wave_multiplier (hCWZ : CWZGoelInputs) :
    ∃ C_ax : ℝ, 0 < C_ax ∧
      ∀ (ν l γ τ S_val vr vz : ℝ),
        0 < ν → 0 < l → 1 ≤ l / ν → l ^ 3 ≤ 9 * (l / ν) →
        0 ≤ γ → γ ≤ (l / ν) / 4 → 0 ≤ S_val →
        AxisymRadialSystem hCWZ ν l γ τ S_val vr vz →
        vr ≤ C_ax * ν⁻¹ * (l / ν) ^ (-(1 / 2 : ℝ)) * (1 + l ^ 2)⁻¹ * S_val ∧
        vz ≤ C_ax * ν⁻¹ * (l / ν) ^ (-(1 / 2 : ℝ)) * l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) * S_val := by
  let C_ax : ℝ := hCWZ.C_cwz + 16 * hCWZ.C_cwz ^ 2
  have hC : 0 < hCWZ.C_cwz := hCWZ.C_cwz_pos
  have hCax_pos : 0 < C_ax := by positivity
  refine ⟨C_ax, hCax_pos, ?_⟩
  intro ν l γ τ S_val vr vz hν hl hq1 hl3 hγ0 hγq hS hsys
  set q := l / ν with hq_def
  set lam : ℂ := (1 + τ / l : ℝ) + Complex.I * (γ / q : ℝ) with hlam_def
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  obtain ⟨Om_a, Om_b, Ra1, Rb1, Om1, hOma_nn, hOmb_nn, hRa_nn, hRb_pos, hOm1_nn, hvr_nn, hvz_nn,
    hOm1_le, hOma_std, hRa_std, hWall, hLarge, hvr_le, hvz_le⟩ := hsys
  change Om_a ≤ hCWZ.C_cwz * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val at hOma_std
  change Ra1 ≤ hCWZ.C_cwz * ν⁻¹ * q ^ (-(5 / 6 : ℝ)) * S_val at hRa_std
  change Om_b / Rb1 ≤ hCWZ.C_cwz * ((q * ‖lam‖) ^ (1 / 4 : ℝ) + q ^ (1 / 3 : ℝ) + 1 + Real.sqrt l) at hWall
  change 2 < ‖lam‖ → (∀ r ∈ Set.Icc (0 : ℝ) 1, ‖lam‖ / 4 ≤ |lam.re - r ^ 2|) →
    Om_a ≤ hCWZ.C_cwz * S_val / (ν * q * ‖lam‖) ∧ Ra1 ≤ hCWZ.C_cwz * S_val / (ν * q * ‖lam‖) at hLarge
  -- Helper: `√l ≤ 3 * q^{1/3}` from `l³ ≤ 9 q` and `q ≥ 1`
  have hrtl_le : Real.sqrt l ≤ 3 * q ^ (1 / 3 : ℝ) := by
    have hl_le : l ≤ (9 * q) ^ (1 / 3 : ℝ) := by
      have h1 : l ^ (3 : ℝ) ≤ 9 * q := by simpa [Real.rpow_ofNat] using hl3
      calc l = (l ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_mul hl.le]; norm_num
        _ ≤ (9 * q) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h9 : (9 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
      have h1 : ((9 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (9 : ℝ) ^ (1 / 3 : ℝ) := by positivity
      nlinarith [sq_nonneg ((9 : ℝ) ^ (1 / 3 : ℝ) - 3)]
    have hq_third : q ^ (1 / 6 : ℝ) ≤ q ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have hrt_le : Real.sqrt l ≤ (9 * q) ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc l ^ (1 / 2 : ℝ) ≤ ((9 * q) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hl.le hl_le (by norm_num)
        _ = (9 * q) ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have h9_sixth : (9 : ℝ) ^ (1 / 6 : ℝ) ≤ 3 := by
      have hle : (9 : ℝ) ^ (1 / 6 : ℝ) ≤ (9 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    calc Real.sqrt l ≤ (9 * q) ^ (1 / 6 : ℝ) := hrt_le
      _ = (9 : ℝ) ^ (1 / 6 : ℝ) * q ^ (1 / 6 : ℝ) := Real.mul_rpow (by norm_num) hq_pos.le
      _ ≤ 3 * q ^ (1 / 3 : ℝ) := mul_le_mul h9_sixth hq_third (by positivity) (by norm_num)
  -- Prove `Om1 ≤ C_ax * ν⁻¹ * q^{-1/2} * S_val` in both cases `‖lam‖ ≤ 2` and `2 < ‖lam‖`
  have hOm1_bound : Om1 ≤ C_ax * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by
    by_cases hlam2 : ‖lam‖ ≤ 2
    · -- Case 1: `‖lam‖ ≤ 2`, RHS of (3.8) is `≤ 7 * q^{1/3}`
      have hq14 : (q * ‖lam‖) ^ (1 / 4 : ℝ) ≤ 2 * q ^ (1 / 3 : ℝ) := by
        have h1 : q * ‖lam‖ ≤ 2 * q := by nlinarith
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        have h3 : q ^ (1 / 4 : ℝ) ≤ q ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
        calc (q * ‖lam‖) ^ (1 / 4 : ℝ) ≤ (2 * q) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * q ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hq_pos.le
          _ ≤ 2 * q ^ (1 / 3 : ℝ) := mul_le_mul h2 h3 (by positivity) (by norm_num)
      have h1_le : (1 : ℝ) ≤ q ^ (1 / 3 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      have hW_le : Om_b / Rb1 ≤ 7 * hCWZ.C_cwz * q ^ (1 / 3 : ℝ) := by
        calc Om_b / Rb1 ≤ hCWZ.C_cwz * ((q * ‖lam‖) ^ (1 / 4 : ℝ) + q ^ (1 / 3 : ℝ) + 1 + Real.sqrt l) := hWall
          _ ≤ hCWZ.C_cwz * (2 * q ^ (1 / 3 : ℝ) + q ^ (1 / 3 : ℝ) + q ^ (1 / 3 : ℝ) + 3 * q ^ (1 / 3 : ℝ)) := by
              nlinarith [hC.le]
          _ = 7 * hCWZ.C_cwz * q ^ (1 / 3 : ℝ) := by ring
      have hpow : q ^ (-(5 / 6 : ℝ)) * q ^ (1 / 3 : ℝ) = q ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hq_pos]; norm_num
      have hprod : (Ra1 / Rb1) * Om_b ≤ 7 * hCWZ.C_cwz ^ 2 * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by
        have hrw : (Ra1 / Rb1) * Om_b = Ra1 * (Om_b / Rb1) := by ring
        rw [hrw]
        calc Ra1 * (Om_b / Rb1)
            ≤ (hCWZ.C_cwz * ν⁻¹ * q ^ (-(5 / 6 : ℝ)) * S_val) * (7 * hCWZ.C_cwz * q ^ (1 / 3 : ℝ)) :=
              mul_le_mul hRa_std hW_le (div_nonneg hOmb_nn hRb_pos.le) (by positivity)
          _ = 7 * hCWZ.C_cwz ^ 2 * ν⁻¹ * (q ^ (-(5 / 6 : ℝ)) * q ^ (1 / 3 : ℝ)) * S_val := by ring
          _ = 7 * hCWZ.C_cwz ^ 2 * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by rw [hpow]
      have hC_sq_nn : 0 ≤ hCWZ.C_cwz ^ 2 * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by positivity
      dsimp only [C_ax]
      linarith [hOm1_le, hOma_std, hprod, hC_sq_nn]
    · -- Case 2: `2 < ‖lam‖`, prove `∀ r ∈ [0, 1], ‖lam‖ / 4 ≤ |lam.re - r²|` and apply `hLarge`!
      push Not at hlam2
      have hlam_pos : 0 < ‖lam‖ := lt_trans (by norm_num) hlam2
      have him : |lam.im| ≤ 1 / 4 := by
        have him_eq : lam.im = γ / q := by
          simp [hlam_def]
        rw [him_eq, abs_of_nonneg (div_nonneg hγ0 hq_pos.le)]
        exact (div_le_iff₀ hq_pos).mpr (by linarith)
      have hre_ge : ‖lam‖ - 1 / 4 ≤ |lam.re| := by
        have htri : ‖lam‖ ≤ |lam.re| + |lam.im| := Complex.norm_le_abs_re_add_abs_im lam
        linarith
      have hsep : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖lam‖ / 4 ≤ |lam.re - r ^ 2| := by
        intro r hr
        have hr2_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
        have htri : |lam.re| - r ^ 2 ≤ |lam.re - r ^ 2| := by
          have := abs_sub_abs_le_abs_sub lam.re (r ^ 2)
          rwa [abs_of_nonneg hr2_nn] at this
        linarith
      obtain ⟨hOma_hi, hRa_hi⟩ := hLarge hlam2 hsep
      -- Bound `(S / (ν q ‖lam‖)) * ((q ‖lam‖)^{1/4} + q^{1/3} + 1 + 3 q^{1/3})`:
      -- Since `‖lam‖ > 2` and `q ≥ 1`:
      --   `(q ‖lam‖)^{1/4} / (q ‖lam‖) = (q ‖lam‖)^{-3/4} ≤ q^{-1/2}`,
      --   `q^{1/3} / (q ‖lam‖) ≤ q^{-2/3} ≤ q^{-1/2}`,
      --   `1 / (q ‖lam‖) ≤ q^{-1/2}`!
      have hq_lam_ge1 : 1 ≤ q * ‖lam‖ := by nlinarith
      have hterm1 : (q * ‖lam‖) ^ (1 / 4 : ℝ) / (q * ‖lam‖) ≤ q ^ (-(1 / 2 : ℝ)) := by
        have h1 : (q * ‖lam‖) ^ (1 / 4 : ℝ) / (q * ‖lam‖) = (q * ‖lam‖) ^ (-(3 / 4 : ℝ)) := by
          conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (q * ‖lam‖), ← Real.rpow_add (by positivity)]
          norm_num
        rw [h1]
        have h2 : (q * ‖lam‖) ^ (-(3 / 4 : ℝ)) ≤ (q * ‖lam‖) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq_lam_ge1 (by norm_num)
        have h3 : (q * ‖lam‖) ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hq_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hq_pos _)
            (Real.rpow_le_rpow hq_pos.le (by nlinarith) (by norm_num))
        exact le_trans h2 h3
      have hterm2 : q ^ (1 / 3 : ℝ) / (q * ‖lam‖) ≤ q ^ (-(1 / 2 : ℝ)) := by
        have h1 : q ^ (1 / 3 : ℝ) / (q * ‖lam‖) ≤ q ^ (1 / 3 : ℝ) / q := by
          exact div_le_div_of_nonneg_left (by positivity) hq_pos (by nlinarith)
        have h2 : q ^ (1 / 3 : ℝ) / q = q ^ (-(2 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one q, ← Real.rpow_add hq_pos]; norm_num
        rw [h2] at h1
        exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
      have hterm3 : (1 : ℝ) / (q * ‖lam‖) ≤ q ^ (-(1 / 2 : ℝ)) := by
        have h1 : (1 : ℝ) / (q * ‖lam‖) ≤ 1 / q := div_le_div_of_nonneg_left zero_le_one hq_pos (by nlinarith)
        have h2 : (1 : ℝ) / q = q ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
        rw [h2] at h1
        exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
      have hprod_hi : (Ra1 / Rb1) * Om_b ≤ 6 * hCWZ.C_cwz ^ 2 * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by
        have hrw : (Ra1 / Rb1) * Om_b = Ra1 * (Om_b / Rb1) := by ring
        rw [hrw]
        calc Ra1 * (Om_b / Rb1)
            ≤ (hCWZ.C_cwz * S_val / (ν * q * ‖lam‖)) *
              (hCWZ.C_cwz * ((q * ‖lam‖) ^ (1 / 4 : ℝ) + q ^ (1 / 3 : ℝ) + 1 + 3 * q ^ (1 / 3 : ℝ))) := by
              refine mul_le_mul hRa_hi ?_ (div_nonneg hOmb_nn hRb_pos.le) (by positivity)
              exact le_trans hWall (mul_le_mul_of_nonneg_left (by linarith) hC.le)
          _ = hCWZ.C_cwz ^ 2 * ν⁻¹ * S_val *
              ((q * ‖lam‖) ^ (1 / 4 : ℝ) / (q * ‖lam‖) + 4 * (q ^ (1 / 3 : ℝ) / (q * ‖lam‖)) + 1 / (q * ‖lam‖)) := by
              field_simp [hν.ne', hq_pos.ne', hlam_pos.ne']
              ring
          _ ≤ hCWZ.C_cwz ^ 2 * ν⁻¹ * S_val * (6 * q ^ (-(1 / 2 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith
          _ = 6 * hCWZ.C_cwz ^ 2 * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by ring
      have hC_sq_nn : 0 ≤ hCWZ.C_cwz ^ 2 * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val := by positivity
      dsimp only [C_ax]
      linarith [hOm1_le, hOma_std, hprod_hi, hC_sq_nn]
  refine ⟨?_, ?_⟩
  · calc vr ≤ (1 + l ^ 2)⁻¹ * Om1 := hvr_le
      _ ≤ (1 + l ^ 2)⁻¹ * (C_ax * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val) :=
          mul_le_mul_of_nonneg_left hOm1_bound (by positivity)
      _ = C_ax * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * (1 + l ^ 2)⁻¹ * S_val := by ring
  · calc vz ≤ l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) * Om1 := hvz_le
      _ ≤ l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) * (C_ax * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val) :=
          mul_le_mul_of_nonneg_left hOm1_bound (by positivity)
      _ = C_ax * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) * S_val := by ring

end PipePeakGrowth
