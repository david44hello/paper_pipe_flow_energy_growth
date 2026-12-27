-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: Sharpness Lower Bounds on Periodic and Infinite Pipes

Proves:
- `exists_annular_bump`: constructs an explicit smooth compactly supported radial bump `χ`
  on `(1/4, 3/4) ⊂ (0, 1)` with `χ(1/2) = 1`.
- `steady_resolvent_lower_bound`: from `steady_disk_order1` applied to our explicit `χ`,
  extracts a positive-measure frequency band `(-δ, δ)` on the infinite pipe via continuity
  of the steady fiberwise inverse at `ℓ = 0`, cancels `√b` (periodic) and `√(2δ)` (infinite),
  and proves `c_low * ν⁻² ≤ ‖R 0‖` uniformly across all `Pipe` geometries.
- `laplace_tail_energy_lower_bound`: directly splits the Hille--Yosida Laplace bound
  `‖R 0‖ ≤ ∫_{0}^∞ ‖S t‖ dt` at `T = A / ν` via `setIntegral_union`, bounds the tail by
  `C_u / c_u * exp(-c_u A) * ν⁻²`, and proves `c' ν⁻² ≤ ⨆ t, ‖S t‖²`.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set Filter
open scoped ContDiff NNReal

/-- Explicit smooth annular bump `χ` on `(1/4, 3/4) ⊂ (0, 1)` with `χ(1/2) = 1`. -/
theorem exists_annular_bump :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      ∃ r1 r2 : ℝ, 0 < r1 ∧ r1 < r2 ∧ r2 < 1 ∧
        (∀ r : ℝ, r ≤ r1 ∨ r2 ≤ r → χ r = 0) ∧
        (∃ r ∈ Set.Ioo r1 r2, χ r ≠ 0) := by
  let b : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 16
      rOut := 1 / 8
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨fun r => b r, b.contDiff, 1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro r hr
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rcases hr with h1 | h2
    · have : |(r : ℝ) - 1 / 2| = 1 / 2 - r := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    · have : |(r : ℝ) - 1 / 2| = r - 1 / 2 := abs_of_nonneg (by linarith)
      linarith
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
    exact one_ne_zero

/-- **Section 7 resolvent lower bound**: Uniform lower bound `c_low * ν⁻² ≤ ‖R 0‖` on both
    periodic pipes (`b ≥ 1`) and the infinite pipe (extracting the positive frequency band
    `(-δ, δ)` from `ContinuousAt uFiberNorm 0`). -/
theorem steady_resolvent_lower_bound {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) :
    ∃ c_low : ℝ, 0 < c_low ∧
      ∀ (P : Pipe) (ν : ℝ) (R0 : SolenoidalSpace P →L[ℂ] SolenoidalSpace P),
        0 < ν → IsResolvent P ν 0 R0 → c_low * ν ^ (-2 : ℝ) ≤ ‖R0‖ := by
  obtain ⟨χ, hχ_smooth, hχ_supp⟩ := exists_annular_bump
  obtain ⟨g0, w0, hg0_pos, hw0_pos, hPer, hInf⟩ := hPDE.steady_disk_order1 χ hχ_smooth hχ_supp
  refine ⟨w0 / g0, div_pos hw0_pos hg0_pos, ?_⟩
  intro P ν R0 hν hR0
  have hν_sq : ν ^ (-2 : ℝ) = (ν ^ 2)⁻¹ := by
    rw [Real.rpow_neg hν.le]; norm_num
  cases P with
  | periodic b hb =>
    obtain ⟨u, g, hGen, hg_sq, hu_sq⟩ := hPer b hb ν hν
    have hR0g : R0 g = u := (hR0 g u).mpr (by simpa only [zero_smul, zero_sub] using hGen)
    have hle : ‖u‖ ≤ ‖R0‖ * ‖g‖ := by
      rw [← hR0g]; exact ContinuousLinearMap.le_opNorm R0 g
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
    have hsq_le : b * (w0 / ν ^ 2) ^ 2 ≤ ‖R0‖ ^ 2 * (b * g0 ^ 2) := by
      have h1 : b * (w0 / ν ^ 2) ^ 2 ≤ b * (2 * w0 / ν ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hb_pos.le
        have hpos : 0 ≤ w0 / ν ^ 2 := by positivity
        nlinarith [show 2 * w0 / ν ^ 2 = 2 * (w0 / ν ^ 2) by ring]
      have h2 : ‖u‖ ^ 2 ≤ ‖R0‖ ^ 2 * ‖g‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg u) hle
        linarith [show (‖R0‖ * ‖g‖) * (‖R0‖ * ‖g‖) = ‖R0‖ ^ 2 * ‖g‖ ^ 2 by ring,
                  show ‖u‖ * ‖u‖ = ‖u‖ ^ 2 by ring]
      rw [hg_sq] at h2
      exact le_trans h1 (le_trans hu_sq h2)
    have hcancel : (w0 / ν ^ 2) ^ 2 ≤ (‖R0‖ * g0) ^ 2 := by
      have : b * (w0 / ν ^ 2) ^ 2 ≤ b * (‖R0‖ * g0) ^ 2 := by linarith
      exact le_of_mul_le_mul_left this hb_pos
    have h2 : w0 / ν ^ 2 ≤ ‖R0‖ * g0 := by
      nlinarith only [hcancel, show 0 ≤ w0 / ν ^ 2 by positivity, show 0 ≤ ‖R0‖ * g0 by positivity]
    have h3 : w0 ≤ ‖R0‖ * g0 * ν ^ 2 := (div_le_iff₀ (sq_pos_of_pos hν)).mp h2
    rw [hν_sq, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hν) hg0_pos)]
    linarith
  | infinite =>
    obtain ⟨uFiberNorm, hcont0, h0_ge, hband⟩ := hInf ν hν
    -- Use continuity of `uFiberNorm` at `ℓ = 0` with `ε = w0 / ν²` to extract a positive band `(-δ, δ)`!
    have hε_pos : 0 < w0 / ν ^ 2 := by positivity
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont0 (w0 / ν ^ 2) hε_pos
    have hband_low : ∀ l ∈ Set.Ioo (-δ) δ, w0 / ν ^ 2 ≤ uFiberNorm l := by
      intro l hl
      have hdist : dist l 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]; exact hl
      have hval := hδ_ball hdist
      rw [Real.dist_eq, abs_lt] at hval
      have h2 : 2 * w0 / ν ^ 2 = 2 * (w0 / ν ^ 2) := by ring
      linarith
    obtain ⟨u, g, hGen, hg_sq, hu_sq⟩ := hband δ hδ_pos hband_low
    have hR0g : R0 g = u := (hR0 g u).mpr (by simpa only [zero_smul, zero_sub] using hGen)
    have hle : ‖u‖ ≤ ‖R0‖ * ‖g‖ := by
      rw [← hR0g]; exact ContinuousLinearMap.le_opNorm R0 g
    have h2δ_pos : 0 < 2 * δ := by positivity
    have hsq_le : (2 * δ) * (w0 / ν ^ 2) ^ 2 ≤ ‖R0‖ ^ 2 * ((2 * δ) * g0 ^ 2) := by
      have h2 : ‖u‖ ^ 2 ≤ ‖R0‖ ^ 2 * ‖g‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg u) hle
        linarith [show (‖R0‖ * ‖g‖) * (‖R0‖ * ‖g‖) = ‖R0‖ ^ 2 * ‖g‖ ^ 2 by ring,
                  show ‖u‖ * ‖u‖ = ‖u‖ ^ 2 by ring]
      rw [hg_sq] at h2
      exact le_trans hu_sq h2
    have hcancel : (w0 / ν ^ 2) ^ 2 ≤ (‖R0‖ * g0) ^ 2 := by
      have : (2 * δ) * (w0 / ν ^ 2) ^ 2 ≤ (2 * δ) * (‖R0‖ * g0) ^ 2 := by linarith
      exact le_of_mul_le_mul_left this h2δ_pos
    have h2 : w0 / ν ^ 2 ≤ ‖R0‖ * g0 := by
      nlinarith only [hcancel, show 0 ≤ w0 / ν ^ 2 by positivity, show 0 ≤ ‖R0‖ * g0 by positivity]
    have h3 : w0 ≤ ‖R0‖ * g0 * ν ^ 2 := (div_le_iff₀ (sq_pos_of_pos hν)).mp h2
    rw [hν_sq, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hν) hg0_pos)]
    linarith

/-- Explicit exponential tail integral `∫_{T}^∞ exp(-α t) dt = α⁻¹ exp(-α T)` for `α > 0`. -/
lemma integral_exp_neg_tail {α T : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => Real.exp (-(α * t))) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, Real.exp (-(α * t))) = α⁻¹ * Real.exp (-(α * T)) := by
  have h1 : (fun t : ℝ => Real.exp (-(α * t))) = (fun t : ℝ => Real.exp (-α * t)) := by
    ext t; ring_nf
  rw [h1]
  have hint := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) T
  have heval := integral_exp_mul_Ioi (neg_lt_zero.mpr hα) T
  refine ⟨hint, ?_⟩
  rw [heval]
  field_simp [hα.ne']

/-- **Section 7 Laplace tail truncation (proved directly from `‖R 0‖ ≤ ∫_0^∞ ‖S t‖ dt`)**:
    Splits `Ioi 0 = Ioc 0 T ∪ Ioi T` at `T = A / ν`, bounds the head by `T * ⨆ t, ‖S t‖` and
    the tail by `(C_u / c_u) * exp(-c_u A) * ν⁻²`, and deduces `c_en ν⁻² ≤ ⨆ t, ‖S t‖²`. -/
theorem laplace_tail_energy_lower_bound
    {P : Pipe} {ν c_u C_u c_low : ℝ}
    (hν : 0 < ν) (hcu : 0 < c_u) (hCu : 0 < C_u) (hclow : 0 < c_low)
    (S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P)
    (R0 : SolenoidalSpace P →L[ℂ] SolenoidalSpace P)
    (hS_bound : ∀ t : ℝ≥0, ‖S t‖ ≤ C_u * ν⁻¹ * Real.exp (-(c_u * ν * (t : ℝ))))
    (hR0_low : c_low * ν ^ (-2 : ℝ) ≤ ‖R0‖)
    (hR0_laplace : ‖R0‖ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖S t.toNNReal‖)
    (hInt_S0 : IntegrableOn (fun t : ℝ => ‖S t.toNNReal‖) (Set.Ioi (0 : ℝ))) :
    let A : ℝ := max 1 ((Real.log (2 * C_u / (c_u * c_low)) + 1) / c_u)
    (c_low / (2 * A)) ^ 2 * ν ^ (-2 : ℝ) ≤ ⨆ t : ℝ≥0, ‖S t‖ ^ 2 := by
  intro A
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T : ℝ := A / ν
  have hT_pos : 0 < T := div_pos hA_pos hν
  have hα_pos : 0 < c_u * ν := mul_pos hcu hν
  -- Boundedness of `‖S t‖` and `‖S t‖²`
  have hBdd1 : BddAbove (Set.range fun t : ℝ≥0 => ‖S t‖) := by
    refine ⟨C_u * ν⁻¹, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hexp1 : Real.exp (-(c_u * ν * (t : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 0 ≤ (t : ℝ) := t.2; nlinarith [hcu, hν])
    calc ‖S t‖ ≤ C_u * ν⁻¹ * Real.exp (-(c_u * ν * (t : ℝ))) := hS_bound t
      _ ≤ C_u * ν⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = C_u * ν⁻¹ := mul_one _
  have hBdd2 : BddAbove (Set.range fun t : ℝ≥0 => ‖S t‖ ^ 2) := by
    refine ⟨(C_u * ν⁻¹) ^ 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hle : ‖S t‖ ≤ C_u * ν⁻¹ := le_trans (le_ciSup hBdd1 t) (ciSup_le fun s => by
      have hexp1 : Real.exp (-(c_u * ν * (s : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have : 0 ≤ (s : ℝ) := s.2; nlinarith [hcu, hν])
      calc ‖S s‖ ≤ C_u * ν⁻¹ * Real.exp (-(c_u * ν * (s : ℝ))) := hS_bound s
        _ ≤ C_u * ν⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = C_u * ν⁻¹ := mul_one _)
    nlinarith [norm_nonneg (S t)]
  -- Prove the Laplace truncation directly by splitting `Ioi 0 = Ioc 0 T ∪ Ioi T`!
  have hInt_head : IntegrableOn (fun t : ℝ => ‖S t.toNNReal‖) (Set.Ioc 0 T) :=
    hInt_S0.mono_set Set.Ioc_subset_Ioi_self
  have hInt_tail : IntegrableOn (fun t : ℝ => ‖S t.toNNReal‖) (Set.Ioi T) :=
    hInt_S0.mono_set (Set.Ioi_subset_Ioi hT_pos.le)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), ‖S t.toNNReal‖) =
      (∫ t in Set.Ioc 0 T, ‖S t.toNNReal‖) + (∫ t in Set.Ioi T, ‖S t.toNNReal‖) := by
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
    rw [hu]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hInt_head hInt_tail
  have hhead_le : (∫ t in Set.Ioc 0 T, ‖S t.toNNReal‖) ≤ T * (⨆ t : ℝ≥0, ‖S t‖) := by
    have hconst : IntegrableOn (fun _ : ℝ => ⨆ t : ℝ≥0, ‖S t‖) (Set.Ioc 0 T) :=
      integrableOn_const (by simp)
    have hmono : (∫ t in Set.Ioc 0 T, ‖S t.toNNReal‖) ≤ ∫ _ in Set.Ioc 0 T, (⨆ t : ℝ≥0, ‖S t‖) :=
      setIntegral_mono_on hInt_head hconst measurableSet_Ioc fun t _ => le_ciSup hBdd1 t.toNNReal
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT_pos.le, smul_eq_mul] at hmono
    exact hmono
  have hLaplace_trunc : ‖R0‖ ≤ T * (⨆ t : ℝ≥0, ‖S t‖) + ∫ t in Set.Ioi T, ‖S t.toNNReal‖ := by
    linarith [hR0_laplace, hsplit, hhead_le]
  -- Bound the tail integral `∫_T^∞ ‖S t‖ dt ≤ (C_u / c_u) * e^{-c_u A} * ν⁻²`
  obtain ⟨hint_exp, heval_exp⟩ := integral_exp_neg_tail (T := T) hα_pos
  have htail_le : (∫ t in Set.Ioi T, ‖S t.toNNReal‖) ≤
      (C_u / c_u) * Real.exp (-(c_u * A)) * ν ^ (-2 : ℝ) := by
    have hpt : ∀ t ∈ Set.Ioi T, ‖S t.toNNReal‖ ≤ C_u * ν⁻¹ * Real.exp (-(c_u * ν * t)) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hT_pos ht
      simpa [Real.coe_toNNReal t ht_pos.le] using hS_bound t.toNNReal
    have hmono : (∫ t in Set.Ioi T, ‖S t.toNNReal‖) ≤
        ∫ t in Set.Ioi T, C_u * ν⁻¹ * Real.exp (-(c_u * ν * t)) :=
      setIntegral_mono_on hInt_tail (hint_exp.const_mul _) measurableSet_Ioi hpt
    rw [integral_const_mul, heval_exp] at hmono
    have hcT : c_u * ν * T = c_u * A := by dsimp only [T]; field_simp [hν.ne']
    have hν2 : ν⁻¹ * (c_u * ν)⁻¹ = c_u⁻¹ * ν ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hν.le, show (ν ^ (2 : ℝ)) = ν * ν by norm_num; ring, mul_inv]; ring
    calc (∫ t in Set.Ioi T, ‖S t.toNNReal‖)
        ≤ C_u * ν⁻¹ * ((c_u * ν)⁻¹ * Real.exp (-(c_u * ν * T))) := hmono
      _ = C_u * (ν⁻¹ * (c_u * ν)⁻¹) * Real.exp (-(c_u * A)) := by rw [hcT]; ring
      _ = (C_u / c_u) * Real.exp (-(c_u * A)) * ν ^ (-2 : ℝ) := by rw [hν2, div_eq_mul_inv]; ring
  have htail_half : (C_u / c_u) * Real.exp (-(c_u * A)) ≤ c_low / 2 := by
    have hcA : Real.log (2 * C_u / (c_u * c_low)) < c_u * A := by
      have hle : (Real.log (2 * C_u / (c_u * c_low)) + 1) / c_u ≤ A := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle hcu.le
      rw [mul_div_cancel₀ _ hcu.ne'] at hmul
      linarith
    have hexp_lt : Real.exp (-(c_u * A)) ≤ (2 * C_u / (c_u * c_low))⁻¹ := by
      rw [Real.exp_neg]
      have hpos_arg : 0 < 2 * C_u / (c_u * c_low) := by positivity
      have h1 : 2 * C_u / (c_u * c_low) ≤ Real.exp (c_u * A) := by
        rw [← Real.exp_log hpos_arg]; exact Real.exp_le_exp.mpr hcA.le
      exact inv_anti₀ hpos_arg h1
    calc (C_u / c_u) * Real.exp (-(c_u * A))
        ≤ (C_u / c_u) * (2 * C_u / (c_u * c_low))⁻¹ := mul_le_mul_of_nonneg_left hexp_lt (by positivity)
      _ = c_low / 2 := by field_simp [hcu.ne', hCu.ne', hclow.ne']
  have hsup_lin : (c_low / (2 * A)) * ν⁻¹ ≤ ⨆ t : ℝ≥0, ‖S t‖ := by
    have htail2 : (∫ t in Set.Ioi T, ‖S t.toNNReal‖) ≤ (c_low / 2) * ν ^ (-2 : ℝ) :=
      le_trans htail_le (mul_le_mul_of_nonneg_right htail_half (Real.rpow_nonneg hν.le _))
    have hT_sup : (c_low / 2) * ν ^ (-2 : ℝ) ≤ (A / ν) * (⨆ t : ℝ≥0, ‖S t‖) := by
      dsimp only [T] at hLaplace_trunc; linarith
    have hν2 : ν ^ (-2 : ℝ) = ν⁻¹ * ν⁻¹ := by
      rw [Real.rpow_neg hν.le, show (ν ^ (2 : ℝ)) = ν * ν by norm_num; ring, mul_inv]
    rw [hν2] at hT_sup
    have h1 : (A / ν) * ((c_low / (2 * A)) * ν⁻¹) = (c_low / 2) * (ν⁻¹ * ν⁻¹) := by
      field_simp [hA_pos.ne', hν.ne']
    have h2 : (A / ν) * ((c_low / (2 * A)) * ν⁻¹) ≤ (A / ν) * (⨆ t : ℝ≥0, ‖S t‖) := by linarith
    exact le_of_mul_le_mul_left h2 (div_pos hA_pos hν)
  have hsup_sq_le : (⨆ t : ℝ≥0, ‖S t‖) ^ 2 ≤ ⨆ t : ℝ≥0, ‖S t‖ ^ 2 := by
    have hsup_nn : 0 ≤ ⨆ t : ℝ≥0, ‖S t‖ := le_trans (norm_nonneg (S 0)) (le_ciSup hBdd1 0)
    have hsup2_nn : 0 ≤ ⨆ t : ℝ≥0, ‖S t‖ ^ 2 := le_trans (sq_nonneg _) (le_ciSup hBdd2 0)
    have hle_rt : (⨆ t : ℝ≥0, ‖S t‖) ≤ Real.sqrt (⨆ t : ℝ≥0, ‖S t‖ ^ 2) := by
      refine ciSup_le fun t => ?_
      rw [← Real.sqrt_sq (norm_nonneg (S t))]
      exact Real.sqrt_le_sqrt (le_ciSup hBdd2 t)
    calc (⨆ t : ℝ≥0, ‖S t‖) ^ 2 ≤ (Real.sqrt (⨆ t : ℝ≥0, ‖S t‖ ^ 2)) ^ 2 := by
          nlinarith only [hsup_nn, hle_rt]
      _ = ⨆ t : ℝ≥0, ‖S t‖ ^ 2 := Real.sq_sqrt hsup2_nn
  have hν2 : (ν⁻¹) ^ 2 = ν ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hν.le, inv_pow]; norm_num
  have hnn_low : 0 ≤ (c_low / (2 * A)) * ν⁻¹ := by positivity
  calc (c_low / (2 * A)) ^ 2 * ν ^ (-2 : ℝ)
      = ((c_low / (2 * A)) * ν⁻¹) ^ 2 := by rw [mul_pow, hν2]
    _ ≤ (⨆ t : ℝ≥0, ‖S t‖) ^ 2 := by nlinarith only [hnn_low, hsup_lin]
    _ ≤ ⨆ t : ℝ≥0, ‖S t‖ ^ 2 := hsup_sq_le

end PipePeakGrowth
