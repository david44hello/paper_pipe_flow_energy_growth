-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
public import PipePeakGrowth.Proofs.ModalReduction
public import PipePeakGrowth.Proofs.ShortWaveAxisym
public import PipePeakGrowth.Proofs.ShortWaveNonAxisym
public import PipePeakGrowth.Proofs.LimitingFace
public import PipePeakGrowth.Proofs.Sharpness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Long-Wave Scaled Disk Problem (Proposition 6.1) and Assembly of Theorem 1.1

Proves:
- `prop_6_1_long_wave`: Proposition 6.1, uniform long-wave resolvent estimate (6.1) for
  `0 < ℓ ≤ K ν`, `|Re s| ≤ δ ν`, via the `π/4`-rotated pressure-free estimate (6.3), large-`|σ|`
  absorption, and compactness contradiction using Lemma 5.1 (`lemma_5_1_limit`).
- `integral_inv_one_add_abs_sq`: explicit proof of `∫_ℝ (1 + |τ| / ν)⁻² dτ = 2 ν`.
- `theorem_1_1_linear`: complete proof of Theorem 1.1 assembling all modes (high-frequency (2.6),
  zero mode `ℓ = 0`, short-wave `n = 0` and `n ≥ 1`, and long-wave `0 < ℓ ≤ K ν`), semigroup
  integration for upper bounds (1.2)--(1.4), and Section 7 lower bounds.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ## 1. Proposition 6.1: Uniform Long-Wave Resolvent Bound (6.1) on Concrete `ScaledDiskSol` -/

/-- Linearity of `DiscD` under complex scalar multiplication. -/
lemma discD_smul {wall : Prop} {i : Fin 2} {f g : DiscScalar} (c : ℂ) (h : DiscD wall i f g) :
    DiscD wall i (c • f) (c • g) := by
  intro φ hφ hcs hw
  have hfg := h φ hφ hcs hw
  have hL : (∫ x, φ x * (c • g) x ∂discMeasure) = c * ∫ x, φ x * g x ∂discMeasure := by
    have hae : (fun x => φ x * (c • g) x) =ᵐ[discMeasure] fun x => c * (φ x * g x) := by
      filter_upwards [Lp.coeFn_smul c g] with x hx
      rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [integral_congr_ae hae, integral_const_mul]
  have hR : (∫ x, fderiv ℝ φ x (Pi.single i 1) * (c • f) x ∂discMeasure) =
      c * ∫ x, fderiv ℝ φ x (Pi.single i 1) * f x ∂discMeasure := by
    have hae : (fun x => fderiv ℝ φ x (Pi.single i 1) * (c • f) x) =ᵐ[discMeasure]
        fun x => c * (fderiv ℝ φ x (Pi.single i 1) * f x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [integral_congr_ae hae, integral_const_mul]
  rw [hL, hR, hfg, mul_neg]

lemma discD1_eq_of_discD {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) {i : Fin 2} {f g : DiscScalar}
    (h : DiscD True i f g) : discD1 i f = g := by
  have hex : ∃ g' : DiscScalar, DiscD True i f g' := ⟨g, h⟩
  simp only [discD1, hex, dite_true]
  exact hPDE.discD_unique (Classical.choose_spec hex) h

lemma discD1_smul {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) {i : Fin 2} {f g : DiscScalar} (c : ℂ)
    (h : DiscD True i f g) : discD1 i (c • f) = c • discD1 i f := by
  rw [discD1_eq_of_discD hPDE (discD_smul c h), discD1_eq_of_discD hPDE h]

/-- Scaling a concrete `ScaledDiskSol` by a real factor `s`. -/
lemma scaledDiskSol_smul {ν κ : ℝ} {σ : ℂ} {a : DiscVector2} {w π : DiscScalar}
    {Fperp : DiscVector2} {Fz : DiscScalar} (s : ℝ)
    (hSol : ScaledDiskSol ν κ σ a w π Fperp Fz) :
    ScaledDiskSol ν κ σ (fun j => (s : ℂ) • a j) ((s : ℂ) • w) ((s : ℂ) • π)
      (fun j => (s : ℂ) • Fperp j) ((s : ℂ) • Fz) := by
  obtain ⟨⟨da, hda⟩, ⟨dw, hdw⟩, hw0, hdiv, htrans, hax⟩ := hSol
  let c : ℂ := (s : ℂ)
  refine ⟨⟨fun i j => c • da i j, fun i j => discD_smul c (hda i j)⟩,
    ⟨fun i => c • dw i, fun i => discD_smul c (hdw i)⟩, ?_, ?_, ?_, ?_⟩
  · have hae : (fun x => (c • w) x) =ᵐ[discMeasure] fun x => c * w x := by
      filter_upwards [Lp.coeFn_smul c w] with x hx; rw [hx]; rfl
    rw [integral_congr_ae hae, integral_const_mul, hw0, mul_zero]
  · intro φ hφ hcs hsub
    have hL : (∫ x, (fderiv ℝ φ x (Pi.single 0 1) * (c • a 0) x +
        fderiv ℝ φ x (Pi.single 1 1) * (c • a 1) x) ∂discMeasure) =
        c * ∫ x, (fderiv ℝ φ x (Pi.single 0 1) * a 0 x + fderiv ℝ φ x (Pi.single 1 1) * a 1 x) ∂discMeasure := by
      have hae : (fun x => fderiv ℝ φ x (Pi.single 0 1) * (c • a 0) x +
          fderiv ℝ φ x (Pi.single 1 1) * (c • a 1) x) =ᵐ[discMeasure]
          fun x => c * (fderiv ℝ φ x (Pi.single 0 1) * a 0 x + fderiv ℝ φ x (Pi.single 1 1) * a 1 x) := by
        filter_upwards [Lp.coeFn_smul c (a 0), Lp.coeFn_smul c (a 1)] with x h0 h1
        rw [h0, h1]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have hR : (∫ x, φ x * (Complex.I * (κ : ℂ) * (c • w) x) ∂discMeasure) =
        c * ∫ x, φ x * (Complex.I * (κ : ℂ) * w x) ∂discMeasure := by
      have hae : (fun x => φ x * (Complex.I * (κ : ℂ) * (c • w) x)) =ᵐ[discMeasure]
          fun x => c * (φ x * (Complex.I * (κ : ℂ) * w x)) := by
        filter_upwards [Lp.coeFn_smul c w] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hL, hR, hdiv φ hφ hcs hsub]
  · intro φ hφ da' hda'
    have hda'_eq : ∀ i j, (∫ x, fderiv ℝ (φ j) x (Pi.single i 1) * da' i j x ∂discMeasure) =
        c * ∫ x, fderiv ℝ (φ j) x (Pi.single i 1) * da i j x ∂discMeasure := by
      intro i j
      have h1 := hda' i j (fun x => fderiv ℝ (φ j) x (Pi.single i 1))
        (((hφ j).1.fderiv_right (by simp)).clm_apply contDiff_const)
        (IsCompact.of_isClosed_subset (hφ j).2.1 (isClosed_tsupport _)
          (closure_minimal (fun x hx => by
            by_contra hnot
            have hnb : φ j =ᶠ[nhds x] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            have hf0 : fderiv ℝ (φ j) x = 0 := by rw [hnb.fderiv_eq]; simp
            exact hx (by simp [hf0])) (isClosed_tsupport (φ j))))
        (Or.inl trivial)
      have h2 := (discD_smul c (hda i j)) (fun x => fderiv ℝ (φ j) x (Pi.single i 1))
        (((hφ j).1.fderiv_right (by simp)).clm_apply contDiff_const)
        (IsCompact.of_isClosed_subset (hφ j).2.1 (isClosed_tsupport _)
          (closure_minimal (fun x hx => by
            by_contra hnot
            have hnb : φ j =ᶠ[nhds x] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            have hf0 : fderiv ℝ (φ j) x = 0 := by rw [hnb.fderiv_eq]; simp
            exact hx (by simp [hf0])) (isClosed_tsupport (φ j))))
        (Or.inl trivial)
      rw [h1, ← h2]
      have hae : (fun x => fderiv ℝ (φ j) x (Pi.single i 1) * (c • da i j) x) =ᵐ[discMeasure]
          fun x => c * (fderiv ℝ (φ j) x (Pi.single i 1) * da i j x) := by
        filter_upwards [Lp.coeFn_smul c (da i j)] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have h1 : ∀ j, (∫ x, φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
        (((ν * κ) ^ 2 : ℝ) : ℂ)) * (c • a j) x) ∂discMeasure) =
        c * ∫ x, φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
          (((ν * κ) ^ 2 : ℝ) : ℂ)) * a j x) ∂discMeasure := by
      intro j
      have hae : (fun x => φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
          (((ν * κ) ^ 2 : ℝ) : ℂ)) * (c • a j) x)) =ᵐ[discMeasure]
          fun x => c * (φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
            (((ν * κ) ^ 2 : ℝ) : ℂ)) * a j x)) := by
        filter_upwards [Lp.coeFn_smul c (a j)] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have h3 : ∀ j, (∫ x, fderiv ℝ (φ j) x (Pi.single j 1) * (c • π) x ∂discMeasure) =
        c * ∫ x, fderiv ℝ (φ j) x (Pi.single j 1) * π x ∂discMeasure := by
      intro j
      have hae : (fun x => fderiv ℝ (φ j) x (Pi.single j 1) * (c • π) x) =ᵐ[discMeasure]
          fun x => c * (fderiv ℝ (φ j) x (Pi.single j 1) * π x) := by
        filter_upwards [Lp.coeFn_smul c π] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have h4 : ∀ j, (∫ x, φ j x * (c • Fperp j) x ∂discMeasure) =
        c * ∫ x, φ j x * Fperp j x ∂discMeasure := by
      intro j
      have hae : (fun x => φ j x * (c • Fperp j) x) =ᵐ[discMeasure]
          fun x => c * (φ j x * Fperp j x) := by
        filter_upwards [Lp.coeFn_smul c (Fperp j)] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    dsimp only [c] at h1 hda'_eq h3 h4
    simp_rw [h1, hda'_eq, h3, h4, ← Finset.mul_sum]
    have := htrans φ hφ da hda
    rw [← mul_add, ← mul_sub, this]
  · intro φ hφ hcs hsub dw' hdw'
    have hdw'_eq : ∀ i, (∫ x, fderiv ℝ φ x (Pi.single i 1) * dw' i x ∂discMeasure) =
        c * ∫ x, fderiv ℝ φ x (Pi.single i 1) * dw i x ∂discMeasure := by
      intro i
      have h1 := hdw' i (fun x => fderiv ℝ φ x (Pi.single i 1))
        ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
        (IsCompact.of_isClosed_subset hcs (isClosed_tsupport _)
          (closure_minimal (fun x hx => by
            by_contra hnot
            have hnb : φ =ᶠ[nhds x] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            have hf0 : fderiv ℝ φ x = 0 := by rw [hnb.fderiv_eq]; simp
            exact hx (by simp [hf0])) (isClosed_tsupport φ)))
        (Or.inl trivial)
      have h2 := (discD_smul c (hdw i)) (fun x => fderiv ℝ φ x (Pi.single i 1))
        ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
        (IsCompact.of_isClosed_subset hcs (isClosed_tsupport _)
          (closure_minimal (fun x hx => by
            by_contra hnot
            have hnb : φ =ᶠ[nhds x] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            have hf0 : fderiv ℝ φ x = 0 := by rw [hnb.fderiv_eq]; simp
            exact hx (by simp [hf0])) (isClosed_tsupport φ)))
        (Or.inl trivial)
      rw [h1, ← h2]
      have hae : (fun x => fderiv ℝ φ x (Pi.single i 1) * (c • dw i) x) =ᵐ[discMeasure]
          fun x => c * (fderiv ℝ φ x (Pi.single i 1) * dw i x) := by
        filter_upwards [Lp.coeFn_smul c (dw i)] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have h1 : (∫ x, φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
        (((ν * κ) ^ 2 : ℝ) : ℂ)) * (c • w) x -
        2 * ((x 0 : ℂ) * (c • a 0) x + (x 1 : ℂ) * (c • a 1) x) +
        Complex.I * (((ν ^ 2 * κ : ℝ) : ℂ)) * (c • π) x) ∂discMeasure) =
        c * ∫ x, φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
          (((ν * κ) ^ 2 : ℝ) : ℂ)) * w x -
          2 * ((x 0 : ℂ) * a 0 x + (x 1 : ℂ) * a 1 x) +
          Complex.I * (((ν ^ 2 * κ : ℝ) : ℂ)) * π x) ∂discMeasure := by
      have hae : (fun x => φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
          (((ν * κ) ^ 2 : ℝ) : ℂ)) * (c • w) x -
          2 * ((x 0 : ℂ) * (c • a 0) x + (x 1 : ℂ) * (c • a 1) x) +
          Complex.I * (((ν ^ 2 * κ : ℝ) : ℂ)) * (c • π) x)) =ᵐ[discMeasure]
          fun x => c * (φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
            (((ν * κ) ^ 2 : ℝ) : ℂ)) * w x -
            2 * ((x 0 : ℂ) * a 0 x + (x 1 : ℂ) * a 1 x) +
            Complex.I * (((ν ^ 2 * κ : ℝ) : ℂ)) * π x)) := by
        filter_upwards [Lp.coeFn_smul c w, Lp.coeFn_smul c (a 0), Lp.coeFn_smul c (a 1), Lp.coeFn_smul c π] with x hw ha0 ha1 hπ
        rw [hw, ha0, ha1, hπ]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have h4 : (∫ x, φ x * (c • Fz) x ∂discMeasure) = c * ∫ x, φ x * Fz x ∂discMeasure := by
      have hae : (fun x => φ x * (c • Fz) x) =ᵐ[discMeasure] fun x => c * (φ x * Fz x) := by
        filter_upwards [Lp.coeFn_smul c Fz] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    dsimp only [c] at h1 hdw'_eq h4
    simp_rw [h1, hdw'_eq, h4, ← Finset.mul_sum, ← mul_add]
    rw [hax φ hφ hcs hsub dw hdw]

lemma discVecL2_smul {s : ℝ} (hs : 0 ≤ s) (a : DiscVector2) :
    discVecL2 (fun j => (s : ℂ) • a j) = s * discVecL2 a := by
  unfold discVecL2
  have h0 : ‖(s : ℂ) • a 0‖ ^ 2 = s ^ 2 * ‖a 0‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : ‖(s : ℂ) • a 1‖ ^ 2 = s ^ 2 * ‖a 1‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h0, h1, ← mul_add, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma discForcingL2_smul {s : ℝ} (hs : 0 ≤ s) (Fperp : DiscVector2) (Fz : DiscScalar) :
    discForcingL2 (fun j => (s : ℂ) • Fperp j) ((s : ℂ) • Fz) = s * discForcingL2 Fperp Fz := by
  unfold discForcingL2
  have h0 : ‖(s : ℂ) • Fperp 0‖ ^ 2 = s ^ 2 * ‖Fperp 0‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : ‖(s : ℂ) • Fperp 1‖ ^ 2 = s ^ 2 * ‖Fperp 1‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : ‖(s : ℂ) • Fz‖ ^ 2 = s ^ 2 * ‖Fz‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h0, h1, h2, ← mul_add, ← mul_add, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma discGradL2_smul {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) {s : ℝ} (hs : 0 ≤ s) {w : DiscScalar}
    (hw : ∃ dw : Fin 2 → DiscScalar, ∀ i : Fin 2, DiscD True i w (dw i)) :
    discGradL2 ((s : ℂ) • w) = s * discGradL2 w := by
  obtain ⟨dw, hdw⟩ := hw
  unfold discGradL2
  rw [discD1_smul hPDE (s : ℂ) (hdw 0), discD1_smul hPDE (s : ℂ) (hdw 1)]
  have h0 : ‖(s : ℂ) • discD1 0 w‖ ^ 2 = s ^ 2 * ‖discD1 0 w‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : ‖(s : ℂ) • discD1 1 w‖ ^ 2 = s ^ 2 * ‖discD1 1 w‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h0, h1, ← mul_add, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma discGradVecL2_smul {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) {s : ℝ} (hs : 0 ≤ s) {a : DiscVector2}
    (ha : ∃ da : Fin 2 → DiscVector2, ∀ i j : Fin 2, DiscD True i (a j) (da i j)) :
    discGradVecL2 (fun j => (s : ℂ) • a j) = s * discGradVecL2 a := by
  obtain ⟨da, hda⟩ := ha
  unfold discGradVecL2
  have hterm : ∀ i j : Fin 2, ‖discD1 i ((s : ℂ) • a j)‖ ^ 2 = s ^ 2 * ‖discD1 i (a j)‖ ^ 2 := fun i j => by
    rw [discD1_smul hPDE (s : ℂ) (hda i j), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

set_option maxHeartbeats 400000 in
/-- **Explicit `π/4` rotation and eq. (6.3)** derived from `bogovskii_tested_identity`:
    multiplying the unrotated complex energy identity by `e = (1/√2)(1 - i sgn(Im σ))`
    and taking real parts yields `(1/4) ‖σ‖ D₀² + (1/4) D₁² ≤ C₁ D₀² + C₂ ‖F‖₂ D₀`. -/
lemma scaled_disk_compact_est
    {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) {K ν κ : ℝ} {σ : ℂ}
    (_hK : 0 < K) (hν : 0 < ν) (hν1 : ν ≤ 1) (hκ0 : 0 < κ) (hκK : κ ≤ K) (hre : |σ.re| ≤ 1)
    (M : ℝ) (hM1 : 1 ≤ M) (hM_big : 4 * (hPDE.C_bog * K) ^ 2 ≤ M) (hMν : M * ν ^ 2 ≤ 1)
    {a : DiscVector2} {w π : DiscScalar} {Fperp : DiscVector2} {Fz : DiscScalar}
    (hSol : ScaledDiskSol ν κ σ a w π Fperp Fz) :
    let D0sq := discVecL2 a ^ 2 + M * ‖w‖ ^ 2
    let D1sq := discGradVecL2 a ^ 2 + M * discGradL2 w ^ 2
    (1 / 4 : ℝ) * ‖σ‖ * D0sq + (1 / 4 : ℝ) * D1sq ≤
      (2 + (hPDE.C_bog * K) ^ 2 + hPDE.C_bog * (1 + K ^ 2 + M)) * D0sq +
        (hPDE.C_bog * (1 + K + M)) * discForcingL2 Fperp Fz * Real.sqrt D0sq := by
  intro D0sq D1sq
  let C_b := hPDE.C_bog
  have hCb : 0 < C_b := hPDE.C_bog_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hD0_nn : 0 ≤ D0sq := by dsimp only [D0sq]; positivity
  have hD1_nn : 0 ≤ D1sq := by dsimp only [D1sq]; positivity
  obtain ⟨zMass, zDiff, zRest, zForce, hId, hMass, hDiff, hRest, hForce⟩ :=
    hPDE.bogovskii_tested_identity ν κ σ a w π Fperp Fz hν hν1 hκ0 hSol M hM1 hMν
  -- Rotate the complex identity by `e = (1 / √2) * (1 - i sgn)` with `‖e‖ = 1`!
  let sgn : ℝ := if 0 ≤ σ.im then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_im : sgn * σ.im = |σ.im| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  let e : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I * (sgn : ℂ))
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he_re : e.re = 1 / Real.sqrt 2 := by
    dsimp only [e]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp
  have he_im : e.im = -(sgn / Real.sqrt 2) := by
    dsimp only [e]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp; ring
  have he_norm : ‖e‖ = 1 := by
    have hnsq : Complex.normSq e = 1 := by
      rw [Complex.normSq_apply, he_re, he_im]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (-(sgn / Real.sqrt 2)) * (-(sgn / Real.sqrt 2))
          = (1 + sgn ^ 2) / (Real.sqrt 2) ^ 2 := by ring
        _ = (1 + 1) / 2 := by rw [hsgn_sq, hsq2]
        _ = 1 := by norm_num
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have heσ_re : (e * σ).re = (σ.re + |σ.im|) / Real.sqrt 2 := by
    rw [Complex.mul_re, he_re, he_im, ← hsgn_im]; ring
  have heD1_re : (e * (D1sq : ℂ)).re = (1 / Real.sqrt 2) * D1sq := by
    rw [Complex.mul_re, he_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hrot_id := congr_arg (fun z : ℂ => (e * z).re) hId
  have hLHS_re : (e * (σ * (D0sq : ℂ) + (D1sq : ℂ) + zMass + zDiff + zRest)).re =
      (e * σ).re * D0sq + (e * (D1sq : ℂ)).re + (e * zMass).re + (e * zDiff).re + (e * zRest).re := by
    simp only [mul_add, Complex.add_re, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hLHS_re, heσ_re, heD1_re] at hrot_id
  -- Bound `|(e * Z).re| ≤ ‖e * Z‖ = ‖Z‖` for each error term
  have hre_le : ∀ z : ℂ, |(e * z).re| ≤ ‖z‖ := fun z => by
    calc |(e * z).re| ≤ ‖e * z‖ := Complex.abs_re_le_norm _
      _ = ‖e‖ * ‖z‖ := norm_mul e z
      _ = ‖z‖ := by rw [he_norm, one_mul]
  have hZm : -(e * zMass).re ≤ ‖zMass‖ := by linarith [(abs_le.mp (hre_le zMass)).1]
  have hZd : -(e * zDiff).re ≤ ‖zDiff‖ := by linarith [(abs_le.mp (hre_le zDiff)).1]
  have hZr : -(e * zRest).re ≤ ‖zRest‖ := by linarith [(abs_le.mp (hre_le zRest)).1]
  have hZf : (e * zForce).re ≤ ‖zForce‖ := le_of_abs_le (hre_le zForce)
  -- Lower bound `σ.re + |σ.im| ≥ ‖σ‖ - 2` when `|σ.re| ≤ 1`
  have hσ_tri : ‖σ‖ ≤ |σ.re| + |σ.im| := by
    have h1 : σ = (σ.re : ℂ) + (σ.im : ℂ) * Complex.I := (Complex.re_add_im σ).symm
    calc ‖σ‖ = ‖(σ.re : ℂ) + (σ.im : ℂ) * Complex.I‖ := by rw [← h1]
      _ ≤ ‖(σ.re : ℂ)‖ + ‖(σ.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |σ.re| + |σ.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have hσ_lb1 : ‖σ‖ - 2 ≤ σ.re + |σ.im| := by
    have hre_lo : -1 ≤ σ.re := (abs_le.mp hre).1
    linarith
  have hrt2_ge1 : 1 ≤ Real.sqrt 2 := by
    have hsq : 1 ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hinv_ge : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [div_le_div_iff₀ (by norm_num) hrt2_pos]; linarith
  have h2div_le : 2 / Real.sqrt 2 ≤ 2 := by rw [div_le_iff₀ hrt2_pos]; linarith
  have hσ_lb : (1 / 2 : ℝ) * ‖σ‖ * D0sq - 2 * D0sq ≤ ((σ.re + |σ.im|) / Real.sqrt 2) * D0sq := by
    have h1 : (‖σ‖ - 2) / Real.sqrt 2 ≤ (σ.re + |σ.im|) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hσ_lb1 hrt2_pos.le
    have h2 : (1 / 2 : ℝ) * ‖σ‖ - 2 ≤ (‖σ‖ - 2) / Real.sqrt 2 := by
      have hsplit : (‖σ‖ - 2) / Real.sqrt 2 = (1 / Real.sqrt 2) * ‖σ‖ - 2 / Real.sqrt 2 := by ring
      rw [hsplit]
      have := mul_le_mul_of_nonneg_right hinv_ge (norm_nonneg σ)
      linarith
    have := mul_le_mul_of_nonneg_right (le_trans h2 h1) hD0_nn
    linarith
  have hD1_lb : (1 / 2 : ℝ) * D1sq ≤ (1 / Real.sqrt 2) * D1sq :=
    mul_le_mul_of_nonneg_right hinv_ge hD1_nn
  -- Absorb `‖zMass‖ ≤ C_b K ‖σ‖ ‖a‖ ‖w‖ ≤ (1/4) ‖σ‖ D0sq`
  have hcross_m : ‖zMass‖ ≤ (1 / 4 : ℝ) * ‖σ‖ * D0sq := by
    have hcoeff : 2 * (C_b * K) ≤ Real.sqrt M := by
      have hsq : (2 * (C_b * K)) ^ 2 ≤ (Real.sqrt M) ^ 2 := by
        rw [Real.sq_sqrt hM_pos.le]; linarith
      nlinarith only [hsq, show 0 ≤ 2 * (C_b * K) by positivity, Real.sqrt_nonneg M]
    have hAM : 2 * (discVecL2 a * (Real.sqrt M * ‖w‖)) ≤ discVecL2 a ^ 2 + M * ‖w‖ ^ 2 := by
      have h1 : 0 ≤ (discVecL2 a - Real.sqrt M * ‖w‖) ^ 2 := sq_nonneg _
      have hrt : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
      nlinarith
    have h1 : C_b * κ * discVecL2 a * ‖w‖ ≤ (1 / 4 : ℝ) * D0sq := by
      have ha_nn : 0 ≤ discVecL2 a := Real.sqrt_nonneg _
      have h2 : C_b * κ * discVecL2 a * ‖w‖ ≤ C_b * K * discVecL2 a * ‖w‖ := by
        have := mul_le_mul_of_nonneg_left hκK hCb.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ha_nn) (norm_nonneg w)
      have h3 : 4 * (C_b * K) * (discVecL2 a * ‖w‖) ≤ 2 * (Real.sqrt M * (discVecL2 a * ‖w‖)) := by
        have : 0 ≤ discVecL2 a * ‖w‖ := mul_nonneg ha_nn (norm_nonneg w)
        nlinarith only [hcoeff, this]
      dsimp only [D0sq]
      linarith
    calc ‖zMass‖ ≤ C_b * κ * ‖σ‖ * discVecL2 a * ‖w‖ := hMass
      _ = ‖σ‖ * (C_b * κ * discVecL2 a * ‖w‖) := by ring
      _ ≤ ‖σ‖ * ((1 / 4 : ℝ) * D0sq) := mul_le_mul_of_nonneg_left h1 (norm_nonneg σ)
      _ = (1 / 4 : ℝ) * ‖σ‖ * D0sq := by ring
  -- Absorb `‖zDiff‖ ≤ C_b K ‖∇a‖ ‖w‖ ≤ (1/4) D1sq + (C_b K)² D0sq`
  have hcross_d : ‖zDiff‖ ≤ (1 / 4 : ℝ) * D1sq + (C_b * K) ^ 2 * D0sq := by
    have hga_nn : 0 ≤ discGradVecL2 a := Real.sqrt_nonneg _
    have h1 : C_b * κ * discGradVecL2 a * ‖w‖ ≤ C_b * K * discGradVecL2 a * ‖w‖ := by
      have := mul_le_mul_of_nonneg_left hκK hCb.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hga_nn) (norm_nonneg w)
    have hAM : C_b * K * discGradVecL2 a * ‖w‖ ≤
        (1 / 4 : ℝ) * discGradVecL2 a ^ 2 + (C_b * K) ^ 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * discGradVecL2 a - C_b * K * ‖w‖)]
    have hga_le : discGradVecL2 a ^ 2 ≤ D1sq := by
      dsimp only [D1sq]; linarith [mul_nonneg hM_pos.le (sq_nonneg (discGradL2 w))]
    have hw_le : ‖w‖ ^ 2 ≤ D0sq := by
      dsimp only [D0sq]; nlinarith [sq_nonneg (discVecL2 a), sq_nonneg ‖w‖, hM1]
    calc ‖zDiff‖ ≤ C_b * κ * discGradVecL2 a * ‖w‖ := hDiff
      _ ≤ C_b * K * discGradVecL2 a * ‖w‖ := h1
      _ ≤ (1 / 4 : ℝ) * discGradVecL2 a ^ 2 + (C_b * K) ^ 2 * ‖w‖ ^ 2 := hAM
      _ ≤ (1 / 4 : ℝ) * D1sq + (C_b * K) ^ 2 * D0sq :=
          add_le_add (mul_le_mul_of_nonneg_left hga_le (by norm_num))
            (mul_le_mul_of_nonneg_left hw_le (sq_nonneg _))
  have hrest_K : ‖zRest‖ ≤ C_b * (1 + K ^ 2 + M) * D0sq := by
    have hκsq : κ ^ 2 ≤ K ^ 2 := by nlinarith only [hκ0, hκK]
    exact le_trans hRest (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hκsq]) hCb.le) hD0_nn)
  have hforce_K : ‖zForce‖ ≤ C_b * (1 + K + M) * discForcingL2 Fperp Fz * Real.sqrt D0sq :=
    le_trans hForce (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hκK]) hCb.le) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  dsimp only [C_b] at hcross_d hrest_K hforce_K
  linarith only [hrot_id, hZm, hZd, hZr, hZf, hσ_lb, hD1_lb, hcross_m, hcross_d, hrest_K, hforce_K]

/-- **Proposition 6.1 (`low`)**: For every fixed `0 < K`, there exist `δ, ν_K, C_K > 0` such that
    for `0 < ν ≤ ν_K`, `0 < κ ≤ K`, `|Re σ| ≤ δ`, every concrete solution of the scaled disk
    resolvent system (6.1) satisfies `(1 + ‖σ‖) (discVecL2 a + ‖w‖) ≤ C_K discForcingL2 Fperp Fz`. -/
theorem prop_6_1_long_wave
    {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) (hCh : ChandlerInputs)
    {K : ℝ} (hK : 0 < K) :
    ∃ δ ν_K C_K : ℝ, 0 < δ ∧ 0 < ν_K ∧ 0 < C_K ∧
      ∀ (ν κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (Fperp : DiscVector2) (Fz : DiscScalar),
        0 < ν → ν ≤ ν_K → 0 < κ → κ ≤ K → |σ.re| ≤ δ →
        ScaledDiskSol ν κ σ a w π Fperp Fz →
        (1 + ‖σ‖) * (discVecL2 a + ‖w‖) ≤ C_K * discForcingL2 Fperp Fz := by
  let C_b := hPDE.C_bog
  have hCb : 0 < C_b := hPDE.C_bog_pos
  let M : ℝ := max 1 (4 * (C_b * K) ^ 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_big : 4 * (C_b * K) ^ 2 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let ν0 : ℝ := min 1 (1 / Real.sqrt M)
  have hν0_pos : 0 < ν0 := lt_min zero_lt_one (by positivity)
  have hMν0 : ∀ ν : ℝ, 0 < ν → ν ≤ ν0 → M * ν ^ 2 ≤ 1 := by
    intro ν hν hle
    have h1 : ν ≤ 1 / Real.sqrt M := le_trans hle (min_le_right _ _)
    have hsq : ν ^ 2 ≤ (1 / Real.sqrt M) ^ 2 := by nlinarith only [hν, h1]
    rw [div_pow, one_pow, Real.sq_sqrt hM_pos.le] at hsq
    have := mul_le_mul_of_nonneg_left hsq hM_pos.le
    rw [mul_one_div_cancel hM_pos.ne'] at this
    exact this
  let C1 : ℝ := 2 + (C_b * K) ^ 2 + C_b * (1 + K ^ 2 + M)
  let C2 : ℝ := C_b * (1 + K + M)
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by positivity
  let R_K : ℝ := 8 * C1 + 4
  have hRK_pos : 0 < R_K := by positivity
  -- Step 1: Large `‖σ‖ ≥ R_K` gives `(1 + ‖σ‖) (discVecL2 a + ‖w‖) ≤ 32 * C2 * discForcingL2 Fperp Fz` directly!
  have hlarge_σ : ∀ (ν κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (Fperp : DiscVector2) (Fz : DiscScalar),
      0 < ν → ν ≤ ν0 → 0 < κ → κ ≤ K → |σ.re| ≤ 1 → R_K ≤ ‖σ‖ →
      ScaledDiskSol ν κ σ a w π Fperp Fz →
      (1 + ‖σ‖) * (discVecL2 a + ‖w‖) ≤ 32 * C2 * discForcingL2 Fperp Fz := by
    intro ν κ σ a w π Fperp Fz hν hν_le hκ0 hκK hre hσ_big hSol
    have hν1 : ν ≤ 1 := le_trans hν_le (min_le_left _ _)
    have h62 := scaled_disk_compact_est hPDE hK hν hν1 hκ0 hκK hre M hM1 hM_big (hMν0 ν hν hν_le) hSol
    set D0 := Real.sqrt (discVecL2 a ^ 2 + M * ‖w‖ ^ 2)
    have hD0_nn : 0 ≤ D0 := Real.sqrt_nonneg _
    have hD0_sq : D0 ^ 2 = discVecL2 a ^ 2 + M * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hD1_nn : 0 ≤ discGradVecL2 a ^ 2 + M * discGradL2 w ^ 2 := by positivity
    have hcoeff : (1 / 16 : ℝ) * (1 + ‖σ‖) ≤ (1 / 4 : ℝ) * ‖σ‖ - C1 := by dsimp only [R_K] at hσ_big; linarith
    have hquad : (1 / 16 : ℝ) * (1 + ‖σ‖) * D0 ^ 2 ≤ C2 * discForcingL2 Fperp Fz * D0 := by
      have h1 : ((1 / 4 : ℝ) * ‖σ‖ - C1) * D0 ^ 2 ≤ C2 * discForcingL2 Fperp Fz * D0 := by
        rw [hD0_sq]; dsimp only [C1, C2]; linarith
      have h2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D0)
      linarith
    have hD0_bound : (1 + ‖σ‖) * D0 ≤ 16 * C2 * discForcingL2 Fperp Fz := by
      by_cases h0 : D0 = 0
      · rw [h0, mul_zero]; have : 0 ≤ discForcingL2 Fperp Fz := Real.sqrt_nonneg _; positivity
      · have hpos : 0 < D0 := lt_of_le_of_ne hD0_nn (Ne.symm h0)
        nlinarith only [hquad, hpos]
    have hsum_le : discVecL2 a + ‖w‖ ≤ 2 * D0 := by
      have ha : discVecL2 a ≤ D0 := by
        have ha_nn : 0 ≤ discVecL2 a := Real.sqrt_nonneg _
        rw [← Real.sqrt_sq ha_nn]
        exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hM_pos.le (sq_nonneg ‖w‖)])
      have hw : ‖w‖ ≤ D0 := by
        rw [← Real.sqrt_sq (norm_nonneg w)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (discVecL2 a), sq_nonneg ‖w‖, hM1])
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 + ‖σ‖)
    linarith
  -- Step 2: Bounded `‖σ‖ ≤ R_K` by contradiction + `disk_compactness` + `lemma_5_1_limit`!
  have hbounded : ∃ δ ν_b C_b' : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ν_b ∧ ν_b ≤ ν0 ∧ 0 < C_b' ∧
      ∀ (ν κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (Fperp : DiscVector2) (Fz : DiscScalar),
        0 < ν → ν ≤ ν_b → 0 < κ → κ ≤ K → |σ.re| ≤ δ → ‖σ‖ ≤ R_K →
        ScaledDiskSol ν κ σ a w π Fperp Fz →
        (1 + ‖σ‖) * (discVecL2 a + ‖w‖) ≤ C_b' * discForcingL2 Fperp Fz := by
    by_contra hno
    push Not at hno
    have hseq_ex : ∀ j : ℕ, ∃ (ν κ : ℝ) (σ : ℂ)
        (a : DiscVector2) (w π : DiscScalar) (Fperp : DiscVector2) (Fz : DiscScalar),
        ScaledDiskSol ν κ σ a w π Fperp Fz ∧
        0 < ν ∧ ν ≤ min ν0 (1 / ((j : ℝ) + 1)) ∧ 0 < κ ∧ κ ≤ K ∧
        |σ.re| ≤ 1 / ((j : ℝ) + 1) ∧ ‖σ‖ ≤ R_K ∧
        discVecL2 a ^ 2 + M * ‖w‖ ^ 2 = 1 ∧
        discForcingL2 Fperp Fz ≤ 1 / ((j : ℝ) + 1) ∧
        discGradVecL2 a ^ 2 + M * discGradL2 w ^ 2 ≤ 4 * (C1 + C2) := by
      intro j
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj_le1 : 1 / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hj1.le
      obtain ⟨ν, κ, σ, a, w, π, Fperp, Fz, hν, hν_le, hκ0, hκK, hre, hσR, hSol, hfail⟩ :=
        hno (1 / ((j : ℝ) + 1)) (min ν0 (1 / ((j : ℝ) + 1))) (2 * (1 + R_K) * ((j : ℝ) + 1))
          (by positivity) hj_le1 (lt_min hν0_pos (by positivity)) (min_le_left _ _) (by positivity)
      have hν_le0 : ν ≤ ν0 := le_trans hν_le (min_le_left _ _)
      have hν1 : ν ≤ 1 := le_trans hν_le0 (min_le_left _ _)
      have hre1 : |σ.re| ≤ 1 := le_trans hre hj_le1
      have h62 := scaled_disk_compact_est hPDE hK hν hν1 hκ0 hκK hre1 M hM1 hM_big (hMν0 ν hν hν_le0) hSol
      set D0 := Real.sqrt (discVecL2 a ^ 2 + M * ‖w‖ ^ 2)
      have hD0_nn : 0 ≤ D0 := Real.sqrt_nonneg _
      have hsum_le : discVecL2 a + ‖w‖ ≤ 2 * D0 := by
        have ha : discVecL2 a ≤ D0 := by
          have ha_nn : 0 ≤ discVecL2 a := Real.sqrt_nonneg _
          rw [← Real.sqrt_sq ha_nn]
          exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hM_pos.le (sq_nonneg ‖w‖)])
        have hw : ‖w‖ ≤ D0 := by
          rw [← Real.sqrt_sq (norm_nonneg w)]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (discVecL2 a), sq_nonneg ‖w‖, hM1])
        linarith
      have hD0_pos : 0 < D0 := by
        by_contra hle; push Not at hle
        have h0 : D0 = 0 := le_antisymm hle hD0_nn
        have hsum0 : discVecL2 a + ‖w‖ = 0 := le_antisymm (by linarith) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        rw [hsum0, mul_zero] at hfail
        have : 0 ≤ 2 * (1 + R_K) * ((j : ℝ) + 1) * discForcingL2 Fperp Fz := by
          have : 0 ≤ discForcingL2 Fperp Fz := Real.sqrt_nonneg _; positivity
        linarith
      -- Normalize by `D0⁻¹ > 0`
      let s : ℝ := D0⁻¹
      have hs_nn : 0 ≤ s := inv_nonneg.mpr hD0_pos.le
      let a' : DiscVector2 := fun i => (s : ℂ) • a i
      let w' : DiscScalar := (s : ℂ) • w
      let π' : DiscScalar := (s : ℂ) • π
      let Fperp' : DiscVector2 := fun i => (s : ℂ) • Fperp i
      let Fz' : DiscScalar := (s : ℂ) • Fz
      have hSol' : ScaledDiskSol ν κ σ a' w' π' Fperp' Fz' := scaledDiskSol_smul s hSol
      have ha'_norm : discVecL2 a' = s * discVecL2 a := discVecL2_smul hs_nn a
      have hw'_norm : ‖w'‖ = s * ‖w‖ := by
        dsimp only [w']; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_nn]
      have hf'_norm : discForcingL2 Fperp' Fz' = s * discForcingL2 Fperp Fz :=
        discForcingL2_smul hs_nn Fperp Fz
      have hga'_norm : discGradVecL2 a' = s * discGradVecL2 a := discGradVecL2_smul hPDE hs_nn hSol.1
      have hgw'_norm : discGradL2 w' = s * discGradL2 w := discGradL2_smul hPDE hs_nn hSol.2.1
      have hd'_norm : discVecL2 a' ^ 2 + M * ‖w'‖ ^ 2 = 1 := by
        rw [ha'_norm, hw'_norm]
        have hsq : D0 ^ 2 = discVecL2 a ^ 2 + M * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
        calc (s * discVecL2 a) ^ 2 + M * (s * ‖w‖) ^ 2
            = (D0 ^ 2)⁻¹ * (discVecL2 a ^ 2 + M * ‖w‖ ^ 2) := by dsimp only [s]; ring
          _ = (D0 ^ 2)⁻¹ * D0 ^ 2 := by rw [hsq]
          _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hD0_pos).ne'
      have hd'_f : discForcingL2 Fperp' Fz' ≤ 1 / ((j : ℝ) + 1) := by
        rw [hf'_norm]
        have h1 : 2 * (1 + R_K) * ((j : ℝ) + 1) * discForcingL2 Fperp Fz < 2 * (1 + R_K) * D0 := by
          have h2 : (1 + ‖σ‖) * (discVecL2 a + ‖w‖) ≤ (1 + R_K) * (2 * D0) :=
            mul_le_mul (by linarith) hsum_le (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)
          linarith
        have hpos_c : 0 < 2 * (1 + R_K) := by positivity
        have h2 : ((j : ℝ) + 1) * discForcingL2 Fperp Fz < D0 := by nlinarith only [h1, hpos_c]
        dsimp only [s]
        rw [inv_mul_eq_div, div_le_div_iff₀ hD0_pos hj1]
        linarith
      have hd'_grad : discGradVecL2 a' ^ 2 + M * discGradL2 w' ^ 2 ≤ 4 * (C1 + C2) := by
        rw [hga'_norm, hgw'_norm]
        have hsq : D0 ^ 2 = discVecL2 a ^ 2 + M * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
        have hD1_le : (1 / 4 : ℝ) * (discGradVecL2 a ^ 2 + M * discGradL2 w ^ 2) ≤
            C1 * D0 ^ 2 + C2 * discForcingL2 Fperp Fz * D0 := by
          rw [hsq]; dsimp only [C1, C2]
          have : 0 ≤ (1 / 4 : ℝ) * ‖σ‖ * (discVecL2 a ^ 2 + M * ‖w‖ ^ 2) := by positivity
          linarith
        have hscaled := mul_le_mul_of_nonneg_left hD1_le (inv_nonneg.mpr (sq_nonneg D0))
        have hLHS : (D0 ^ 2)⁻¹ * ((1 / 4 : ℝ) * (discGradVecL2 a ^ 2 + M * discGradL2 w ^ 2)) =
            (1 / 4 : ℝ) * ((s * discGradVecL2 a) ^ 2 + M * (s * discGradL2 w) ^ 2) := by dsimp only [s]; ring
        have hRHS : (D0 ^ 2)⁻¹ * (C1 * D0 ^ 2 + C2 * discForcingL2 Fperp Fz * D0) =
            C1 + C2 * (s * discForcingL2 Fperp Fz) := by dsimp only [s]; field_simp [hD0_pos.ne']
        rw [hLHS, hRHS] at hscaled
        have hf_le1 : s * discForcingL2 Fperp Fz ≤ 1 := by rw [← hf'_norm]; exact le_trans hd'_f hj_le1
        have : C2 * (s * discForcingL2 Fperp Fz) ≤ C2 := by nlinarith only [hC2_pos, hf_le1]
        linarith
      exact ⟨ν, κ, σ, a', w', π', Fperp', Fz', hSol', hν, hν_le, hκ0, hκK, hre, hσR, hd'_norm, hd'_f, hd'_grad⟩
    choose νs κs σs as ws πs Fperps Fzs hprops using hseq_ex
    have hlim_zero : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hν_lim : Tendsto νs atTop (𝓝 0) :=
      squeeze_zero (fun j => (hprops j).2.1.le) (fun j => le_trans (hprops j).2.2.1 (min_le_right _ _)) hlim_zero
    have hre_lim : Tendsto (fun j => (σs j).re) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => by simpa [Real.norm_eq_abs] using (hprops j).2.2.2.2.2.1) hlim_zero
    have hf_lim : Tendsto (fun j => discForcingL2 (Fperps j) (Fzs j)) atTop (𝓝 0) :=
      squeeze_zero (fun j => Real.sqrt_nonneg _) (fun j => (hprops j).2.2.2.2.2.2.2.2.1) hlim_zero
    obtain ⟨κ_lim, σ_lim, a, w, π, d0, hκ_nn, hσ_re, hSol, hne⟩ :=
      hPDE.disk_compactness K M hK hM1 νs κs σs as ws πs Fperps Fzs
        (fun j => (hprops j).1) hν_lim
        (fun j => (hprops j).2.1)
        (fun j => ⟨(hprops j).2.2.2.1, (hprops j).2.2.2.2.1⟩)
        hre_lim
        ⟨R_K, fun j => (hprops j).2.2.2.2.2.2.1⟩
        (fun j => (hprops j).2.2.2.2.2.2.2.1)
        hf_lim
        ⟨4 * (C1 + C2), fun j => (hprops j).2.2.2.2.2.2.2.2.2⟩
    have hzero := lemma_5_1_limit hPDE hCh hκ_nn hσ_re hSol
    rcases hne with ha | hw
    · exact ha hzero.1
    · exact hw hzero.2
  obtain ⟨δ, ν_b, C_b', hδ_pos, hδ_le1, hνb_pos, hνb_le0, hCb'_pos, hbd⟩ := hbounded
  refine ⟨δ, ν_b, max (32 * C2) C_b', hδ_pos, hνb_pos, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro ν κ σ a w π Fperp Fz hν hν_le hκ0 hκK hre hSol
  by_cases hσ : R_K ≤ ‖σ‖
  · exact le_trans (hlarge_σ ν κ σ a w π Fperp Fz hν (le_trans hν_le hνb_le0) hκ0 hκK (le_trans hre hδ_le1) hσ hSol)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · push Not at hσ
    exact le_trans (hbd ν κ σ a w π Fperp Fz hν hν_le hκ0 hκK hre hσ.le hSol)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-! ## 2. Explicit Plancherel Weight Integral `∫_ℝ (1 + |τ| / ν)⁻² dτ = 2 ν` -/

/-- Exact evaluation of the long-wave Plancherel integral: `∫ τ : ℝ, (1 + |τ| / ν)⁻² = 2 ν`. -/
theorem integral_inv_one_add_abs_sq {ν : ℝ} (hν : 0 < ν) :
    (∫ τ : ℝ, (1 + |τ| / ν) ^ (-2 : ℝ)) = 2 * ν := by
  -- Half-line `(0, ∞)` integral equals `ν` via FTC (`d/dτ (-(ν / (1 + τ / ν))) = (1 + τ / ν)⁻²`)
  let F : ℝ → ℝ := fun τ => -(ν / (1 + τ / ν))
  have hF_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((1 + τ / ν) ^ (-2 : ℝ)) τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ
    have hden_pos : 0 < 1 + τ / ν := by positivity
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t / ν) (1 / ν) τ := by
      convert (hasDerivAt_const τ (1 : ℝ)).add ((hasDerivAt_id τ).div_const ν) using 1
      · ext t; rfl
      · ring
    have hd2 : HasDerivAt (fun t : ℝ => ν / (1 + t / ν)) (-(ν * (1 / ν)) / (1 + τ / ν) ^ 2) τ := by
      convert (hasDerivAt_const τ ν).div hd1 hden_pos.ne' using 1
      ring
    convert hd2.neg using 1
    rw [Real.rpow_neg hden_pos.le, show (1 + τ / ν) ^ (2 : ℝ) = (1 + τ / ν) ^ (2 : ℕ) by norm_num]
    field_simp [hν.ne', hden_pos.ne']
  have hF_cont0 : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    have hc : ContinuousAt F 0 := by
      dsimp only [F]
      refine ContinuousAt.neg (ContinuousAt.div continuousAt_const ?_ (by norm_num))
      exact continuousAt_const.add (continuousAt_id.div_const ν)
    exact hc.continuousWithinAt
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hden : Tendsto (fun τ : ℝ => 1 + τ / ν) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Tendsto.atTop_div_const hν tendsto_id)
    have hdiv : Tendsto (fun τ : ℝ => ν / (1 + τ / ν)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [F] using hdiv.neg
  have hint_pos : IntegrableOn (fun τ : ℝ => (1 + τ / ν) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont0 hF_deriv
      (fun τ hτ => Real.rpow_nonneg (by have : 0 < τ := hτ; positivity) _) hF_top
  have hpos_half : (∫ τ in Set.Ioi (0 : ℝ), (1 + τ / ν) ^ (-2 : ℝ)) = ν := by
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont0 hF_deriv hint_pos hF_top
    have hF0 : F 0 = -ν := by simp [F]
    rw [hF0] at heval
    linarith
  -- Match `(1 + |τ| / ν)⁻²` on `Ioi 0` and `Iic 0` by evenness
  have hIoi_eq : (∫ τ in Set.Ioi (0 : ℝ), (1 + |τ| / ν) ^ (-2 : ℝ)) = ν := by
    calc (∫ τ in Set.Ioi (0 : ℝ), (1 + |τ| / ν) ^ (-2 : ℝ))
        = ∫ τ in Set.Ioi (0 : ℝ), (1 + τ / ν) ^ (-2 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by rw [abs_of_pos hτ]
      _ = ν := hpos_half
  have hint_Ioi : IntegrableOn (fun τ : ℝ => (1 + |τ| / ν) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    have hcongr : EqOn (fun τ : ℝ => (1 + |τ| / ν) ^ (-2 : ℝ)) (fun τ : ℝ => (1 + τ / ν) ^ (-2 : ℝ)) (Set.Ioi 0) :=
      fun τ hτ => by dsimp only; rw [abs_of_pos hτ]
    exact (integrableOn_congr_fun hcongr measurableSet_Ioi).mpr hint_pos
  have hIic_eq : (∫ τ in Set.Iic (0 : ℝ), (1 + |τ| / ν) ^ (-2 : ℝ)) = ν := by
    have hcomp : (∫ τ in Set.Iic (0 : ℝ), (1 + |τ| / ν) ^ (-2 : ℝ)) =
        ∫ τ in Set.Ioi (0 : ℝ), (1 + |(-τ)| / ν) ^ (-2 : ℝ) := by
      have h := (integral_comp_neg_Ioi (f := fun τ : ℝ => (1 + |τ| / ν) ^ (-2 : ℝ)) (0 : ℝ)).symm
      simpa only [neg_zero] using h
    rw [hcomp]
    simp_rw [abs_neg]
    exact hIoi_eq
  have hint_Iio : IntegrableOn (fun τ : ℝ => (1 + |τ| / ν) ^ (-2 : ℝ)) (Set.Iio (0 : ℝ)) := by
    have h1 : IntegrableOn (fun τ : ℝ => (1 + |(-τ)| / ν) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      simpa only [abs_neg] using hint_Ioi
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x; simp
    have h2 : IntegrableOn ((fun τ : ℝ => (1 + |τ| / ν) ^ (-2 : ℝ)) ∘ Neg.neg)
        ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ)) volume := by
      rw [hpre]; exact h1
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h2
  have hint_Iic : IntegrableOn (fun τ : ℝ => (1 + |τ| / ν) ^ (-2 : ℝ)) (Set.Iic (0 : ℝ)) :=
    (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp hint_Iio
  have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  rw [← setIntegral_univ, hunion, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi,
      hIic_eq, hIoi_eq]
  ring

/-! ## 3. Full Assembly of Theorem 1.1 -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1.1 (`thm:linear`)**: Full proof assembling Sections 2--7. -/
theorem theorem_1_1_linear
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
          (⨆ τ : ℝ, ‖R τ‖) ≤ C * ν ^ (-2 : ℝ) := by
  have hlam : 0 < hPDE.lambda1 := hPDE.lambda1_pos
  have hCs : 0 < hPDE.C_source := hPDE.C_source_pos
  -- Step 1: Choose `K, ν_sw, γ_sw` for short-wave Goel/CWZ conditions
  obtain ⟨K, ν_sw, γ_sw, hK1, hKK0, hνsw_pos, hνsw_le1, hγsw_pos, hγsw_le, hGoel⟩ :=
    goel_margin_conditions hCWZ (hPDE.lambda1 / 4) (by positivity)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  -- Step 2: Apply Proposition 6.1 (`prop_6_1_long_wave`) at this fixed `K`
  obtain ⟨δ, ν_lw, C_long, hδ_pos, hνlw_pos, hClong_pos, hProp61⟩ :=
    prop_6_1_long_wave hPDE hCh hK_pos
  -- Step 3: Get short-wave multipliers for `n = 0` and `n ≥ 1`
  obtain ⟨C_ax, hCax_pos, hAxisym⟩ := axisym_short_wave_multiplier hCWZ
  obtain ⟨C_na, hCna_pos, hNonAxisym⟩ := nonaxisym_short_wave_multiplier hCWZ
  -- Step 4: Get Section 7 steady resolvent lower bound
  obtain ⟨c_low, hclow_pos, hLowR0⟩ := steady_resolvent_lower_bound hPDE
  -- Choose unified `γ`, `νStar`, and modal constant `C_mod`
  let γ : ℝ := min γ_sw (δ / 2)
  have hγ_pos : 0 < γ := lt_min hγsw_pos (by positivity)
  have hγ_lam : γ ≤ hPDE.lambda1 / 4 := le_trans (min_le_left _ _) hγsw_le
  have hγ_δ : γ ≤ δ / 2 := min_le_right _ _
  let νStar : ℝ := min ν_sw ν_lw
  have hνStar_pos : 0 < νStar := lt_min hνsw_pos hνlw_pos
  let C_v : ℝ := max C_ax C_na * hPDE.C_source ^ 2
  have hCv_pos : 0 < C_v := by positivity
  let C_p_sw : ℝ := (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v) ^ 2
  let C_p_z : ℝ := hPDE.C_source ^ 2
  let C_p_lw : ℝ := (Real.sqrt 2 * C_long) ^ 2
  let C_p : ℝ := 1 + C_p_sw + (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v) +
    C_p_z + hPDE.C_source + C_p_lw + Real.sqrt 2 * C_long
  have hCp_pos : 0 < C_p := by dsimp only [C_p, C_p_sw, C_p_z, C_p_lw]; positivity
  have hCp_ge_sw_a : hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v ≤ C_p := by
    dsimp only [C_p, C_p_sw, C_p_z, C_p_lw]; linarith [sq_nonneg (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v), sq_nonneg hPDE.C_source, sq_nonneg (Real.sqrt 2 * C_long), mul_nonneg (Real.sqrt_nonneg 2) hClong_pos.le]
  have hCp_ge_sw_b : C_p_sw ≤ C_p := by
    dsimp only [C_p, C_p_z, C_p_lw]; linarith [div_nonneg hCs.le (Real.sqrt_nonneg hPDE.lambda1), hCv_pos, sq_nonneg hPDE.C_source, sq_nonneg (Real.sqrt 2 * C_long), mul_nonneg (Real.sqrt_nonneg 2) hClong_pos.le]
  have hCp_ge_z_a : hPDE.C_source ≤ C_p := by
    dsimp only [C_p, C_p_sw, C_p_z, C_p_lw]; linarith [sq_nonneg (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v), div_nonneg hCs.le (Real.sqrt_nonneg hPDE.lambda1), hCv_pos, sq_nonneg hPDE.C_source, sq_nonneg (Real.sqrt 2 * C_long), mul_nonneg (Real.sqrt_nonneg 2) hClong_pos.le]
  have hCp_ge_z_b : hPDE.C_source ^ 2 ≤ C_p := by
    dsimp only [C_p, C_p_sw, C_p_z, C_p_lw]; linarith [sq_nonneg (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v), div_nonneg hCs.le (Real.sqrt_nonneg hPDE.lambda1), hCv_pos, sq_nonneg (Real.sqrt 2 * C_long), mul_nonneg (Real.sqrt_nonneg 2) hClong_pos.le]
  have hCp_ge_lw_a : Real.sqrt 2 * C_long ≤ C_p := by
    dsimp only [C_p, C_p_sw, C_p_z, C_p_lw]; linarith [sq_nonneg (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v), div_nonneg hCs.le (Real.sqrt_nonneg hPDE.lambda1), hCv_pos, sq_nonneg hPDE.C_source, sq_nonneg (Real.sqrt 2 * C_long)]
  have hCp_ge_lw_b : C_p_lw ≤ C_p := by
    dsimp only [C_p, C_p_sw, C_p_z]; linarith [sq_nonneg (hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v), div_nonneg hCs.le (Real.sqrt_nonneg hPDE.lambda1), hCv_pos, sq_nonneg hPDE.C_source, mul_nonneg (Real.sqrt_nonneg 2) hClong_pos.le]
  let C_hi : ℝ := 3 * Real.sqrt (12 + 48 / hPDE.lambda1) + Real.sqrt (1 + 4 / hPDE.lambda1)
  let C_prod_mod : ℝ := 2 * Real.sqrt (3 + 6 / hPDE.lambda1 + 12 * C_p) + C_p
  let C_mod : ℝ := max C_hi C_prod_mod
  have hCmod_pos : 0 < C_mod := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  -- Laplace tail truncation parameter `A` and final constants `c_fin, C_fin`
  let A_lap : ℝ := max 1 ((Real.log (2 * C_mod / (γ * c_low)) + 1) / γ)
  have hAlap_pos : 0 < A_lap := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_fin : ℝ := min γ (min c_low ((c_low / (2 * A_lap)) ^ 2))
  let C_fin : ℝ := max C_mod (max (C_mod ^ 2) (C_mod / γ))
  have hcfin_pos : 0 < c_fin := lt_min hγ_pos (lt_min hclow_pos (by positivity))
  have hCfin_pos : 0 < C_fin := lt_of_lt_of_le hCmod_pos (le_max_left _ _)
  refine ⟨c_fin, C_fin, νStar, hcfin_pos, hCfin_pos, hνStar_pos, ?_⟩
  intro P ν hν hν_le
  have hν_sw : ν ≤ ν_sw := le_trans hν_le (min_le_left _ _)
  have hν_lw : ν ≤ ν_lw := le_trans hν_le (min_le_right _ _)
  have hν1 : ν ≤ 1 := le_trans hν_sw hνsw_le1
  -- Invoke `modal_to_semigroup` with Chandler Thm 1.1, Prop. 6.1, and our modal proof across all `(n, l)`!
  obtain ⟨M_ch, C_ch, hMch_neg, hCch1, hCh_pipe⟩ := hCh.linearStability ν hν
  have hmod_all : ∀ (n : ℕ) (l : ℝ), 0 ≤ l →
      ∀ (m : ModalData),
        ((1 / 2 : ℝ) * m.supU ^ 2 ≤
          (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2) →
        (ν * m.gradL2 ^ 2 ≤
          (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2) →
        (hPDE.lambda1 * m.uL2 ^ 2 ≤ m.gradL2 ^ 2) →
        ((((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2) * m.uL2 ^ 2 ≤ m.gradL2 ^ 2)) →
        (m.wL2 ≤ m.uL2 ∧ m.uzL2 ≤ m.uL2) →
        (m.supP + Real.sqrt ν * m.gradPL2 ≤ hPDE.C_source * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2)) →
        (m.wPL2 ≤ m.pL2 ∧ m.pzL2 ≤ m.pL2 ∧ hPDE.lambda1 * m.pL2 ^ 2 ≤ m.gradPL2 ^ 2) →
        (m.wL2 ≤ m.wPL2 + m.wVL2 ∧ m.uzL2 ≤ m.pzL2 + m.vzL2) →
        (l = 0 →
          m.wL2 ≤ hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2) ∧
          m.uzL2 ≤ hPDE.C_source * ν ^ (-(3 / 2 : ℝ)) * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2)) →
        (K * ν ≤ l →
          hCWZ.K0 ≤ l / ν → ν / min l 1 ≤ hCWZ.nu0 →
          ν ≤ hCWZ.C1 * min l 1 → ν * l ≤ hCWZ.C2 → ν ≤ hCWZ.C3 * l →
          γ * ν ≤ hCWZ.cStar * Real.sqrt (ν * l / (2 * Real.pi)) →
          ∀ M_w M_z : ℝ, 0 ≤ M_w → 0 ≤ M_z →
            (n = 0 → ∀ (τ S_val vr vz : ℝ), 0 ≤ S_val →
              AxisymRadialSystem hCWZ ν l γ τ S_val vr vz →
              vr ≤ M_w * S_val ∧ vz ≤ M_z * S_val) →
            (1 ≤ n → ∀ (τ S_val W_L2 vz_L2 : ℝ), 0 ≤ S_val →
              NonAxisymRadialSystem hCWZ n ν l γ τ S_val W_L2 vz_L2 →
              W_L2 ≤ M_w * S_val ∧ vz_L2 ≤ M_z * S_val) →
            m.wVL2 ≤ M_w * (hPDE.C_source * l * m.gradPL2) ∧
            m.vzL2 ≤ M_z * (hPDE.C_source * l * m.gradPL2)) →
        (0 < l → l ≤ K * ν → γ ≤ δ / 2 →
          m.wL2 + ν * m.uzL2 ≤
            C_long * (Real.sqrt (∫ τ : ℝ, (1 + |τ| / ν) ^ (-2 : ℝ)) * ν⁻¹ * m.uIn + ν⁻¹ * m.gL2)) →
        m.supU + Real.sqrt ν * m.gradL2 + m.wL2 ≤
          C_mod * ν⁻¹ * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2) := by
    intro n l hl m hE_sup hE_grad hP hPol hWz hp hpP htri hZero hShort hLong
    set X := m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2
    have hX_nn : 0 ≤ X := add_nonneg m.uIn_nn (mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn)
    -- Split high-frequency `(2.6)` vs inside the box `n, l ≤ 3 ν^{-1/2}`
    rcases modal_high_freq_or_box (n := n) (l := l) hν hν1 hl with hhi | ⟨_, hl_box⟩
    · -- Regime 1: High-frequency viscous absorption
      have hd := modal_high_freq_direct hν hν1 hγ_pos.le hlam hγ_lam hhi m hE_sup hE_grad hP hPol hWz
      exact le_trans hd (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hν.le)) hX_nn)
    · -- Inside the box `l ≤ 3 ν^{-1/2}`: prove `(2.5)` with `C_p` in all 3 sub-regimes (`l = 0`, `0 < l < K ν`, `K ν ≤ l`)!
      have h25 : m.wL2 ≤ C_p * ν⁻¹ * X ∧ m.wL2 * m.uzL2 ≤ C_p * ν ^ (-2 : ℝ) * X ^ 2 := by
        rcases hl.eq_or_lt with rfl | hl_pos
        · -- Sub-regime 2a: Exact zero mode `l = 0`
          obtain ⟨hw0, hz0⟩ := hZero rfl
          have hν_m12_le : ν ^ (-(1 / 2 : ℝ)) ≤ ν⁻¹ := by
            rw [Real.rpow_neg hν.le, ← Real.rpow_neg_one ν, Real.rpow_neg hν.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hν _) (Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num))
          have hCp_ge1 : hPDE.C_source ≤ C_p := hCp_ge_z_a
          have hCp_ge2 : hPDE.C_source ^ 2 ≤ C_p := hCp_ge_z_b
          have hpow2 : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(3 / 2 : ℝ)) = ν ^ (-2 : ℝ) := by
            rw [← Real.rpow_add hν]; norm_num
          refine ⟨?_, ?_⟩
          · calc m.wL2 ≤ hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * X := hw0
              _ ≤ C_p * ν⁻¹ * X := by
                have h1 := mul_le_mul hCp_ge1 hν_m12_le (by positivity) hCp_pos.le
                exact mul_le_mul_of_nonneg_right h1 hX_nn
          · calc m.wL2 * m.uzL2
                ≤ (hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * X) * (hPDE.C_source * ν ^ (-(3 / 2 : ℝ)) * X) :=
                  mul_le_mul hw0 hz0 m.uzL2_nn (by positivity)
              _ = hPDE.C_source ^ 2 * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(3 / 2 : ℝ))) * X ^ 2 := by ring
              _ = hPDE.C_source ^ 2 * ν ^ (-2 : ℝ) * X ^ 2 := by rw [hpow2]
              _ ≤ C_p * ν ^ (-2 : ℝ) * X ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp_ge2 (by positivity)) (sq_nonneg _)
        · by_cases hshort_l : K * ν ≤ l
          · -- Sub-regime 2b: Short waves `K ν ≤ l ≤ 3 ν^{-1/2}`
            obtain ⟨hK0_l, hnu0_l, hC1_l, hC2_l, hC3_l, hγ_marg_sw, hγ_q_sw⟩ :=
              hGoel ν l hν hν_sw hshort_l hl_box
            have hγ_le_sw : γ ≤ γ_sw := min_le_left _ _
            have hγ_marg : γ * ν ≤ hCWZ.cStar * Real.sqrt (ν * l / (2 * Real.pi)) :=
              le_trans (mul_le_mul_of_nonneg_right hγ_le_sw hν.le) hγ_marg_sw
            have hγ_q : γ ≤ (l / ν) / 4 := le_trans hγ_le_sw hγ_q_sw
            have hq1 : 1 ≤ l / ν := le_trans hK1 ((le_div_iff₀ hν).mpr hshort_l)
            have hl3 : l ^ 3 ≤ 9 * (l / ν) := cube_le_nine_q hν hl_pos.le hl_box
            set d := min (Real.sqrt l) 1
            have hd_pos : 0 < d := lt_min (Real.sqrt_pos.mpr hl_pos) zero_lt_one
            let M_w : ℝ := max C_ax C_na * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ))))
            let M_z : ℝ := max C_ax C_na * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ))))
            have hMw_nn : 0 ≤ M_w := by positivity
            have hMz_nn : 0 ≤ M_z := by positivity
            have hden_pos : 0 < l * ν ^ (-(1 / 2 : ℝ)) := mul_pos hl_pos (Real.rpow_pos_of_pos hν _)
            -- Supply our proved `axisym_short_wave_multiplier` (`n = 0`) and `nonaxisym_short_wave_multiplier` (`1 ≤ n`)!
            have hSW_v := hShort hshort_l hK0_l hnu0_l hC1_l hC2_l hC3_l hγ_marg M_w M_z hMw_nn hMz_nn
              (by
                intro _ τ S_val vr vz hS hsys
                obtain ⟨hvr, hvz⟩ := hAxisym ν l γ τ S_val vr vz hν hl_pos hq1 hl3 hγ_pos.le hγ_q hS hsys
                have hq_m12 : ν⁻¹ * (l / ν) ^ (-(1 / 2 : ℝ)) = ν⁻¹ * Real.sqrt l / (l * ν ^ (-(1 / 2 : ℝ))) := by
                  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), Real.div_rpow hl_pos.le hν.le, Real.rpow_neg hν.le]
                  have hl_div : l ^ (1 / 2 : ℝ) / l = (l ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg_one l, ← Real.rpow_add hl_pos, ← Real.rpow_neg hl_pos.le]; norm_num
                  have h1 : (ν ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
                  have h2 : (l ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hl_pos _).ne'
                  calc ν⁻¹ * (l ^ (1 / 2 : ℝ) / ν ^ (1 / 2 : ℝ))⁻¹
                      = ν⁻¹ * (l ^ (1 / 2 : ℝ))⁻¹ / (ν ^ (1 / 2 : ℝ))⁻¹ := by field_simp [hν.ne', h1, h2]
                    _ = ν⁻¹ * (l ^ (1 / 2 : ℝ) / l) / (ν ^ (1 / 2 : ℝ))⁻¹ := by rw [hl_div]
                    _ = ν⁻¹ * l ^ (1 / 2 : ℝ) / (l * (ν ^ (1 / 2 : ℝ))⁻¹) := by field_simp [hν.ne', hl_pos.ne', h1, h2]
                have hfac1 : Real.sqrt l * (1 + l ^ 2)⁻¹ ≤ d := by
                  refine le_min ?_ ?_
                  · have hinv : (1 + l ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg l])
                    calc Real.sqrt l * (1 + l ^ 2)⁻¹ ≤ Real.sqrt l * 1 := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
                      _ = Real.sqrt l := mul_one _
                  · rw [← div_eq_mul_inv, div_le_one (by positivity)]
                    have hsq2 : (Real.sqrt l) ^ 2 ≤ (1 + l ^ 2) ^ 2 := by
                      rw [Real.sq_sqrt hl_pos.le]
                      nlinarith only [sq_nonneg l, sq_nonneg (l - 1), hl_pos]
                    nlinarith only [hsq2, Real.sqrt_nonneg l, sq_nonneg l]
                have hfac2 : Real.sqrt l * (l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ))) ≤ d⁻¹ := by
                  have h1 : (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
                    rw [Real.rpow_neg (by positivity)]
                    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [sq_nonneg l]) (by norm_num))
                  have h2 : Real.sqrt l * l⁻¹ = (Real.sqrt l)⁻¹ := by
                    have hsq : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl_pos.le
                    have hpos := Real.sqrt_pos.mpr hl_pos
                    apply mul_left_cancel₀ hpos.ne'
                    rw [mul_inv_cancel₀ hpos.ne']
                    calc Real.sqrt l * (Real.sqrt l * l⁻¹) = (Real.sqrt l * Real.sqrt l) * l⁻¹ := by ring
                      _ = l * l⁻¹ := by rw [hsq]
                      _ = 1 := mul_inv_cancel₀ hl_pos.ne'
                  have h3 : (Real.sqrt l)⁻¹ ≤ d⁻¹ := inv_anti₀ hd_pos (min_le_left _ _)
                  calc Real.sqrt l * (l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)))
                      = (Real.sqrt l * l⁻¹) * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) := by ring
                    _ ≤ (Real.sqrt l)⁻¹ * 1 := by rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ ≤ d⁻¹ := by linarith
                refine ⟨?_, ?_⟩
                · calc vr ≤ C_ax * (ν⁻¹ * (l / ν) ^ (-(1 / 2 : ℝ))) * (1 + l ^ 2)⁻¹ * S_val := by linarith
                    _ = C_ax * (ν⁻¹ * (Real.sqrt l * (1 + l ^ 2)⁻¹) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by rw [hq_m12]; ring
                    _ ≤ max C_ax C_na * (ν⁻¹ * d / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
                        have h1 := mul_le_mul (le_max_left C_ax C_na)
                          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac1 (inv_nonneg.mpr hν.le)) hden_pos.le)
                          (by positivity) (by positivity)
                        exact mul_le_mul_of_nonneg_right h1 hS
                · calc vz ≤ C_ax * (ν⁻¹ * (l / ν) ^ (-(1 / 2 : ℝ))) * (l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ))) * S_val := by linarith
                    _ = C_ax * (ν⁻¹ * (Real.sqrt l * (l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)))) / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
                        rw [hq_m12]; ring
                    _ ≤ max C_ax C_na * (ν⁻¹ * d⁻¹ / (l * ν ^ (-(1 / 2 : ℝ)))) * S_val := by
                        have h1 := mul_le_mul (le_max_left C_ax C_na)
                          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac2 (inv_nonneg.mpr hν.le)) hden_pos.le)
                          (by positivity) (by positivity)
                        exact mul_le_mul_of_nonneg_right h1 hS)
              (by
                intro hn1 τ S_val W_L2 vz_L2 hS hsys
                obtain ⟨hW, hZ⟩ := hNonAxisym n ν l γ τ S_val W_L2 vz_L2 hn1 hν hl_pos hq1 hl3 hγ_pos.le hS hsys
                refine ⟨?_, ?_⟩
                · exact le_trans hW (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_ax C_na) (by positivity)) hS)
                · exact le_trans hZ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_ax C_na) (by positivity)) hS))
            -- Substitute `m.gradPL2 ≤ C_source * ν^{-1/2} * X` into `hSW_v` to get (3.2)!
            have hgradP_le : m.gradPL2 ≤ hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * X := by
              have h1 : Real.sqrt ν * m.gradPL2 ≤ hPDE.C_source * X := by linarith [m.supP_nn]
              have hrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
              have hpow : (Real.sqrt ν)⁻¹ = ν ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hν.le]
              calc m.gradPL2 = (Real.sqrt ν)⁻¹ * (Real.sqrt ν * m.gradPL2) := by field_simp [hrt.ne']
                _ ≤ (Real.sqrt ν)⁻¹ * (hPDE.C_source * X) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hrt.le)
                _ = hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * X := by rw [hpow]; ring
            have hvW : m.wVL2 ≤ C_v * ν⁻¹ * d * X := by
              calc m.wVL2 ≤ M_w * (hPDE.C_source * l * m.gradPL2) := hSW_v.1
                _ ≤ M_w * (hPDE.C_source * l * (hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * X)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgradP_le (by positivity)) hMw_nn
                _ = max C_ax C_na * hPDE.C_source ^ 2 * ν⁻¹ * d *
                      ((l * ν ^ (-(1 / 2 : ℝ))) / (l * ν ^ (-(1 / 2 : ℝ)))) * X := by dsimp only [M_w]; ring
                _ = C_v * ν⁻¹ * d * X := by rw [div_self hden_pos.ne', mul_one]
            have hvZ : m.vzL2 ≤ C_v * ν⁻¹ * d⁻¹ * X := by
              calc m.vzL2 ≤ M_z * (hPDE.C_source * l * m.gradPL2) := hSW_v.2
                _ ≤ M_z * (hPDE.C_source * l * (hPDE.C_source * ν ^ (-(1 / 2 : ℝ)) * X)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgradP_le (by positivity)) hMz_nn
                _ = max C_ax C_na * hPDE.C_source ^ 2 * ν⁻¹ * d⁻¹ *
                      ((l * ν ^ (-(1 / 2 : ℝ))) / (l * ν ^ (-(1 / 2 : ℝ)))) * X := by dsimp only [M_z]; ring
                _ = C_v * ν⁻¹ * d⁻¹ * X := by rw [div_self hden_pos.ne', mul_one]
            have hν_le_l : ν ≤ l := le_trans (by nlinarith only [hK1, hν]) hshort_l
            obtain ⟨hW_sw, hP_sw⟩ := modal_from_transport_subtraction hν hν1 hν_le_l hlam hCs.le hCv_pos.le
              m hp hpP htri hvW hvZ
            have hCp_a : hPDE.C_source / Real.sqrt hPDE.lambda1 + C_v ≤ C_p := hCp_ge_sw_a
            have hCp_b : C_p_sw ≤ C_p := hCp_ge_sw_b
            exact ⟨le_trans hW_sw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp_a (inv_nonneg.mpr hν.le)) hX_nn),
              le_trans hP_sw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp_b (Real.rpow_nonneg hν.le (-2 : ℝ))) (sq_nonneg _))⟩
          · -- Sub-regime 2c: Long waves `0 < l < K ν` via Proposition 6.1 + `integral_inv_one_add_abs_sq`!
            push Not at hshort_l
            have hLw := hLong hl_pos hshort_l.le hγ_δ
            rw [integral_inv_one_add_abs_sq hν] at hLw
            have hrt_2nu : Real.sqrt (2 * ν) * ν⁻¹ = Real.sqrt 2 * ν ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), mul_assoc]
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one ν, ← Real.rpow_add hν]
              norm_num
            have hν_inv : ν⁻¹ = ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hν]; norm_num; rw [Real.rpow_neg_one]
            have hLw_X : m.wL2 + ν * m.uzL2 ≤ Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X := by
              have hrt2_ge1 : 1 ≤ Real.sqrt 2 := by
                have hsq : 1 ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
                nlinarith only [hsq, Real.sqrt_nonneg 2]
              have h1 : Real.sqrt (2 * ν) * ν⁻¹ * m.uIn + ν⁻¹ * m.gL2 ≤ Real.sqrt 2 * ν ^ (-(1 / 2 : ℝ)) * X := by
                rw [hrt_2nu, hν_inv]
                dsimp only [X]
                have hnn_g : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) * m.gL2 := by
                  have := m.gL2_nn; positivity
                nlinarith only [hrt2_ge1, hnn_g]
              calc m.wL2 + ν * m.uzL2
                  ≤ C_long * (Real.sqrt (2 * ν) * ν⁻¹ * m.uIn + ν⁻¹ * m.gL2) := hLw
                _ ≤ C_long * (Real.sqrt 2 * ν ^ (-(1 / 2 : ℝ)) * X) := mul_le_mul_of_nonneg_left h1 hClong_pos.le
                _ = Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X := by ring
            have hw_lw : m.wL2 ≤ Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X := by
              linarith [mul_nonneg hν.le m.uzL2_nn]
            have hz_lw : m.uzL2 ≤ Real.sqrt 2 * C_long * ν ^ (-(3 / 2 : ℝ)) * X := by
              have h1 : ν * m.uzL2 ≤ Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X := by linarith [m.wL2_nn]
              have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν.le)
              rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul] at h2
              have hpow : ν⁻¹ * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(3 / 2 : ℝ)) := by
                rw [← Real.rpow_neg_one ν, ← Real.rpow_add hν]; norm_num
              calc m.uzL2 ≤ ν⁻¹ * (Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X) := h2
                _ = Real.sqrt 2 * C_long * (ν⁻¹ * ν ^ (-(1 / 2 : ℝ))) * X := by ring
                _ = Real.sqrt 2 * C_long * ν ^ (-(3 / 2 : ℝ)) * X := by rw [hpow]
            have hν_m12_le : ν ^ (-(1 / 2 : ℝ)) ≤ ν⁻¹ := by
              rw [Real.rpow_neg hν.le, ← Real.rpow_neg_one ν, Real.rpow_neg hν.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hν _) (Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num))
            have hCp_a : Real.sqrt 2 * C_long ≤ C_p := hCp_ge_lw_a
            have hCp_b : C_p_lw ≤ C_p := hCp_ge_lw_b
            have hpow2 : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(3 / 2 : ℝ)) = ν ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hν]; norm_num
            refine ⟨?_, ?_⟩
            · calc m.wL2 ≤ Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X := hw_lw
                _ ≤ C_p * ν⁻¹ * X := mul_le_mul_of_nonneg_right (mul_le_mul hCp_a hν_m12_le (by positivity) hCp_pos.le) hX_nn
            · calc m.wL2 * m.uzL2
                  ≤ (Real.sqrt 2 * C_long * ν ^ (-(1 / 2 : ℝ)) * X) * (Real.sqrt 2 * C_long * ν ^ (-(3 / 2 : ℝ)) * X) :=
                    mul_le_mul hw_lw hz_lw m.uzL2_nn (by positivity)
                _ = C_p_lw * (ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(3 / 2 : ℝ))) * X ^ 2 := by dsimp only [C_p_lw]; ring
                _ = C_p_lw * ν ^ (-2 : ℝ) * X ^ 2 := by rw [hpow2]
                _ ≤ C_p * ν ^ (-2 : ℝ) * X ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp_b (by positivity)) (sq_nonneg _)
      -- Apply `modal_energy_from_product` to deduce (2.3) from (2.5)!
      have h23 := modal_energy_from_product hν hν1 hγ_pos.le hlam hγ_lam hCp_pos.le m hE_sup hE_grad hP h25.1 h25.2
      exact le_trans h23 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hν.le)) hX_nn)
  -- Apply `hPDE.modal_to_semigroup` to obtain `S` and `R`!
  obtain ⟨S, R, hSem, hRes, hS_bound, hR_int⟩ :=
    hPDE.modal_to_semigroup P ν γ K δ C_long C_mod hν hγ_pos hK_pos hδ_pos hClong_pos hCmod_pos
      ⟨M_ch, C_ch, hMch_neg, hCch1, hCh_pipe P⟩
      (fun κ σ a w π Fperp Fz hκ0 hκK hre hSol => hProp61 ν κ σ a w π Fperp Fz hν hν_lw hκ0 hκK hre hSol)
      hmod_all
  -- Define imaginary-axis resolvent `R_imag τ = R (Complex.I * τ)`
  let R_imag : ℝ → SolenoidalSpace P →L[ℂ] SolenoidalSpace P := fun τ => R (Complex.I * (τ : ℂ))
  have hR_imag : ∀ τ : ℝ, IsResolvent P ν (Complex.I * (τ : ℂ)) (R_imag τ) := fun τ =>
    hRes (Complex.I * (τ : ℂ)) (by simp; positivity)
  -- Prove `IntegrableOn (fun t => ‖S t.toNNReal‖) (Set.Ioi T)` for all `T ≥ 0`
  have hS_int : ∀ T : ℝ, 0 ≤ T → IntegrableOn (fun t : ℝ => ‖S t.toNNReal‖) (Set.Ioi T) := by
    intro T hT
    obtain ⟨hint_exp, _⟩ := integral_exp_neg_tail (α := γ * ν) (T := T) (mul_pos hγ_pos hν)
    refine (hint_exp.const_mul (C_mod * ν⁻¹)).mono' ?_ ?_
    · -- `t ↦ ‖S t.toNNReal‖` is lower-semicontinuous (supremum of continuous functions `t ↦ ‖S t.toNNReal u‖`!),
      -- hence measurable!
      have hlsc : LowerSemicontinuous (fun t : ℝ => ‖S t.toNNReal‖) := by
        intro t y hy
        -- By definition of opNorm, `∃ u : SolenoidalSpace P, ‖u‖ ≤ 1 ∧ y < ‖S t.toNNReal u‖`
        have hlt_exists : ∃ u : SolenoidalSpace P, ‖u‖ ≤ 1 ∧ y < ‖S t.toNNReal u‖ := by
          by_contra hall; push Not at hall
          have hle : ‖S t.toNNReal‖ ≤ max y 0 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun u => ?_
            by_cases hu0 : ‖u‖ = 0
            · rw [norm_eq_zero.mp hu0, map_zero, norm_zero, mul_zero]
            · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
              have hunit : ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ ≤ 1 := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
              have h1 := hall (((‖u‖⁻¹ : ℝ) : ℂ) • u) hunit
              rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
              rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at h2
              exact le_trans h2 (by rw [mul_comm ‖u‖ y]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le)
          rcases le_total y 0 with hy0 | hy0
          · have h0y : 0 ≤ y := by simpa using hall 0 (by simp)
            rw [max_eq_right hy0] at hle; linarith
          · rw [max_eq_left hy0] at hle; linarith
        obtain ⟨u, hu1, hyu⟩ := hlt_exists
        have hcont_u : Continuous (fun s : ℝ => ‖S s.toNNReal u‖) :=
          ((hSem.2.2.1 u).comp continuous_real_toNNReal).norm
        filter_upwards [(isOpen_lt continuous_const hcont_u).mem_nhds hyu] with s hs
        calc y < ‖S s.toNNReal u‖ := hs
          _ ≤ ‖S s.toNNReal‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖S s.toNNReal‖ * 1 := mul_le_mul_of_nonneg_left hu1 (ContinuousLinearMap.opNorm_nonneg _)
          _ = ‖S s.toNNReal‖ := mul_one _
      exact hlsc.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
      have ht_nn : 0 ≤ t := le_trans hT ht.le
      simpa [Real.coe_toNNReal t ht_nn] using hS_bound t.toNNReal
  -- Upper bound on `∫_0^∞ ‖S t‖ dt ≤ (C_mod / γ) * ν⁻²`
  have hint_0_le : (∫ t in Set.Ioi (0 : ℝ), ‖S t.toNNReal‖) ≤ (C_mod / γ) * ν ^ (-2 : ℝ) := by
    obtain ⟨hint_exp, heval_exp⟩ := integral_exp_neg_tail (α := γ * ν) (T := 0) (mul_pos hγ_pos hν)
    have hmono : (∫ t in Set.Ioi (0 : ℝ), ‖S t.toNNReal‖) ≤
        ∫ t in Set.Ioi (0 : ℝ), C_mod * ν⁻¹ * Real.exp (-(γ * ν * t)) := by
      refine setIntegral_mono_on (hS_int 0 le_rfl) (hint_exp.const_mul _) measurableSet_Ioi fun t ht => ?_
      simpa [Real.coe_toNNReal t ht.le] using hS_bound t.toNNReal
    rw [integral_const_mul, heval_exp, mul_zero, neg_zero, Real.exp_zero, mul_one] at hmono
    have hν2 : ν⁻¹ * (γ * ν)⁻¹ = γ⁻¹ * ν ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hν.le, show ν ^ (2 : ℝ) = ν * ν by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring,
          mul_inv, mul_inv]; ring
    calc (∫ t in Set.Ioi (0 : ℝ), ‖S t.toNNReal‖) ≤ C_mod * ν⁻¹ * (γ * ν)⁻¹ := hmono
      _ = C_mod * (ν⁻¹ * (γ * ν)⁻¹) := by ring
      _ = (C_mod / γ) * ν ^ (-2 : ℝ) := by rw [hν2, div_eq_mul_inv]; ring
  -- Assemble all 9 clauses of Theorem 1.1!
  have hS_bdd : BddAbove (Set.range fun t : ℝ≥0 => ‖S t‖ ^ 2) := by
    refine ⟨C_mod ^ 2 * ν ^ (-2 : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    have hexp1 : Real.exp (-(γ * ν * (t : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have ht2 : 0 ≤ (t : ℝ) := t.2; have hgn : 0 ≤ γ * ν := mul_nonneg hγ_pos.le hν.le; nlinarith only [hgn, ht2])
    have hle : ‖S t‖ ≤ C_mod * ν⁻¹ := by
      calc ‖S t‖ ≤ C_mod * ν⁻¹ * Real.exp (-(γ * ν * (t : ℝ))) := hS_bound t
        _ ≤ C_mod * ν⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = C_mod * ν⁻¹ := mul_one _
    have hν2 : (ν⁻¹) ^ 2 = ν ^ (-2 : ℝ) := by rw [Real.rpow_neg hν.le, inv_pow]; norm_num
    calc ‖S t‖ ^ 2 ≤ (C_mod * ν⁻¹) ^ 2 := by nlinarith only [norm_nonneg (S t), hle]
      _ = C_mod ^ 2 * ν ^ (-2 : ℝ) := by rw [mul_pow, hν2]
  have hR_bdd : BddAbove (Set.range fun τ : ℝ => ‖R_imag τ‖) := by
    refine ⟨(C_mod / γ) * ν ^ (-2 : ℝ), ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact le_trans (hR_int (Complex.I * (τ : ℂ)) (by simp)) hint_0_le
  have hR0_eq : R_imag 0 = R 0 := by simp [R_imag]
  have hR0_low : c_low * ν ^ (-2 : ℝ) ≤ ‖R_imag 0‖ := by
    rw [hR0_eq]; exact hLowR0 P ν (R 0) hν (hRes 0 (by simp; positivity))
  have hEn_low : (c_low / (2 * A_lap)) ^ 2 * ν ^ (-2 : ℝ) ≤ ⨆ t : ℝ≥0, ‖S t‖ ^ 2 :=
    laplace_tail_energy_lower_bound hν hγ_pos hCmod_pos hclow_pos S (R 0) hS_bound
      (by rwa [← hR0_eq]) (hR_int 0 (by simp)) (hS_int 0 le_rfl)
  refine ⟨S, R_imag, hSem, hR_imag, ?_, hS_bdd, ?_, ?_, hR_bdd, ?_, ?_, ?_⟩
  · -- (1.2) semigroup bound
    intro t
    have hc_le : c_fin ≤ γ := min_le_left _ _
    have hC_ge : C_mod ≤ C_fin := le_max_left _ _
    have hexp : Real.exp (-(γ * ν * (t : ℝ))) ≤ Real.exp (-(c_fin * ν * (t : ℝ))) :=
      Real.exp_le_exp.mpr (by have hvt : 0 ≤ ν * (t : ℝ) := mul_nonneg hν.le t.2; nlinarith only [hc_le, hvt])
    calc ‖S t‖ ≤ C_mod * ν⁻¹ * Real.exp (-(γ * ν * (t : ℝ))) := hS_bound t
      _ ≤ C_fin * ν⁻¹ * Real.exp (-(c_fin * ν * (t : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (inv_nonneg.mpr hν.le)) hexp (by positivity) (by positivity)
  · -- (1.3) lower bound
    exact le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by positivity)) hEn_low
  · -- (1.3) upper bound
    have hC_ge : C_mod ^ 2 ≤ C_fin := le_trans (le_max_left _ _) (le_max_right _ _)
    refine ciSup_le fun t => ?_
    have h1 := le_trans (le_ciSup hS_bdd t) (ciSup_le fun s => by
      have hexp1 : Real.exp (-(γ * ν * (s : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have hs2 : 0 ≤ (s : ℝ) := s.2; have hgn : 0 ≤ γ * ν := mul_nonneg hγ_pos.le hν.le; nlinarith only [hgn, hs2])
      have hle : ‖S s‖ ≤ C_mod * ν⁻¹ := by
        calc ‖S s‖ ≤ C_mod * ν⁻¹ * Real.exp (-(γ * ν * (s : ℝ))) := hS_bound s
          _ ≤ C_mod * ν⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = C_mod * ν⁻¹ := mul_one _
      have hν2 : (ν⁻¹) ^ 2 = ν ^ (-2 : ℝ) := by rw [Real.rpow_neg hν.le, inv_pow]; norm_num
      calc ‖S s‖ ^ 2 ≤ (C_mod * ν⁻¹) ^ 2 := by nlinarith only [norm_nonneg (S s), hle]
        _ = C_mod ^ 2 * ν ^ (-2 : ℝ) := by rw [mul_pow, hν2])
    exact le_trans h1 (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  · -- (1.4) lower bound
    exact le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by positivity)) hR0_low
  · -- (1.4) middle inequality `‖R 0‖ ≤ ⨆ τ, ‖R τ‖`
    exact le_ciSup hR_bdd 0
  · -- (1.4) upper bound
    have hC_ge : C_mod / γ ≤ C_fin := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ciSup_le fun τ => ?_
    exact le_trans (le_trans (hR_int (Complex.I * (τ : ℂ)) (by simp)) hint_0_le)
      (mul_le_mul_of_nonneg_right hC_ge (by positivity))

end PipePeakGrowth
