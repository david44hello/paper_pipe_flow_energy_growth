-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuous Witnesses and `dirichletSq` Lower Bound

Verifies that:
1. Both pipe geometries (`Pipe.infinite` and `Pipe.periodic 1 le_rfl`) are instantiated.
2. `SolenoidalSpace P`, `WeakD`, `StokesGraph`, `Generator`, `ScaledDiskSol`, `LimitingDiskSol`
   are concretely inhabited and non-vacuous.
3. The variational Dirichlet eigenvalue `dirichletSq n` has a concrete smooth nonzero witness
   `f(r) = r (1 - r)` and satisfies `(n : ℝ) ^ 2 ≤ dirichletSq n` and `(n : ℝ) ≤ √(dirichletSq n)`
   for every `n : ℕ`, ruling out any Lean totalized-integral degeneracy.
-/

@[expose] public section

namespace PipePeakGrowth

open MeasureTheory Set
open scoped ContDiff NNReal

def examplePeriodicPipe : Pipe := Pipe.periodic 1 le_rfl

lemma baseProfile_axis : baseProfile 0 = 1 := by norm_num [baseProfile]

lemma baseProfile_wall : baseProfile 1 = 0 := by norm_num [baseProfile]

lemma origin_mem_pipe : (0 : Point) ∈ pipe := by simp [pipe]

lemma origin_mem_cell (P : Pipe) : (0 : Point) ∈ P.cell := by
  cases P with
  | infinite => exact origin_mem_pipe
  | periodic b hb =>
    refine ⟨origin_mem_pipe, ?_⟩
    simp only [Set.mem_Ico, Pi.zero_apply]
    exact ⟨le_rfl, lt_of_lt_of_le zero_lt_one hb⟩

lemma zero_solenoidal (P : Pipe) : Solenoidal (0 : Velocity P) :=
  (solenoidalSubmodule P).zero_mem

lemma zero_weakD (P : Pipe) (wall : Prop) (i : Fin 3) :
    WeakD wall i (0 : Velocity P) (0 : Velocity P) := by
  intro φ _ _ j
  have h0 : ∀ᵐ x ∂P.μ, ((0 : Velocity P) : Point → Vector3) x = 0 :=
    Lp.coeFn_zero Vector3 2 P.μ
  have hL : (∫ x, φ x * (0 : Velocity P) x j ∂P.μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    change φ x * ((0 : Velocity P) : Point → Vector3) x j = 0
    rw [hx]; simp
  have hR : (∫ x, partialD i φ x * (0 : Velocity P) x j ∂P.μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    change partialD i φ x * ((0 : Velocity P) : Point → Vector3) x j = 0
    rw [hx]; simp
  rw [hL, hR, neg_zero]

lemma zero_inH10 (P : Pipe) : InH10 P (0 : Velocity P) :=
  ⟨fun _ => 0, fun i => zero_weakD P True i⟩

lemma zero_inH2 (P : Pipe) : InH2 P (0 : Velocity P) :=
  ⟨fun _ => 0, fun _ _ => 0, fun i => zero_weakD P True i, fun _i j => zero_weakD P False j⟩

lemma zero_isRealField (P : Pipe) : IsRealField P (0 : Velocity P) := by
  filter_upwards [Lp.coeFn_zero Vector3 2 P.μ] with x hx j
  change (((0 : Velocity P) : Point → Vector3) x j).im = 0
  rw [hx]; simp

lemma zero_stokesGraph (P : Pipe) : StokesGraph P (0 : Velocity P) (0 : Velocity P) := by
  refine ⟨zero_solenoidal P, zero_solenoidal P, fun _ => 0, fun _ _ => 0,
    fun i => zero_weakD P True i, fun i j => zero_weakD P False j, ?_⟩
  intro v _
  have h0 : ∀ᵐ x ∂P.μ, (0 : Velocity P) x = 0 := Lp.coeFn_zero Vector3 2 P.μ
  have hL : (∫ x, inner ℂ (v x) ((0 : Velocity P) x) ∂P.μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp only [hx, Pi.zero_apply, inner_zero_right]
  have hR : (∫ x, inner ℂ (v x) (∑ _i : Fin 3, (0 : Velocity P) x) ∂P.μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp only [hx, Pi.zero_apply, Finset.sum_const_zero, inner_zero_right]
  rw [hL, hR, neg_zero]

lemma zero_generator (P : Pipe) (ν : ℝ) : Generator P ν (0 : Velocity P) (0 : Velocity P) := by
  refine ⟨zero_solenoidal P, zero_solenoidal P, fun _ => 0, fun _ _ => 0,
    fun i => zero_weakD P True i, fun i j => zero_weakD P False j, ?_⟩
  intro v _
  have h0 : ∀ᵐ x ∂P.μ, (0 : Velocity P) x = 0 := Lp.coeFn_zero Vector3 2 P.μ
  have hL : (∫ x, inner ℂ (v x) ((0 : Velocity P) x) ∂P.μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp only [hx, Pi.zero_apply, inner_zero_right]
  have hR : (∫ x, inner ℂ (v x)
      ((ν : ℝ) • (∑ _i : Fin 3, (0 : Velocity P) x) - (baseFlow x 2) • (0 : Velocity P) x +
        EuclideanSpace.single 2 (2 * Wfield x ((0 : Velocity P) x))) ∂P.μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    have hsing : (EuclideanSpace.single (2 : Fin 3) (0 : ℂ) : Vector3) = 0 := by
      ext i; simp [EuclideanSpace.single]
    simp only [hx, Pi.zero_apply, Finset.sum_const_zero, smul_zero, sub_self,
      Wfield, PiLp.zero_apply, mul_zero, add_zero, hsing, inner_zero_right]
  rw [hL, hR]

lemma zero_discD (wall : Prop) (i : Fin 2) :
    DiscD wall i (0 : DiscScalar) (0 : DiscScalar) := by
  intro φ _ _ _
  have h0 : ∀ᵐ x ∂discMeasure, ((0 : DiscScalar) : DiscPoint → ℂ) x = 0 :=
    Lp.coeFn_zero ℂ 2 discMeasure
  have hL : (∫ x, φ x * (0 : DiscScalar) x ∂discMeasure) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx; rw [hx]; simp
  have hR : (∫ x, fderiv ℝ φ x (Pi.single i 1) * (0 : DiscScalar) x ∂discMeasure) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx; rw [hx]; simp
  rw [hL, hR, neg_zero]

private lemma hasCompactSupport_fderiv_apply {ψ : DiscPoint → ℂ} (hcs : HasCompactSupport ψ) (i : Fin 2) :
    HasCompactSupport (fun x => fderiv ℝ ψ x (Pi.single i 1)) := by
  refine IsCompact.of_isClosed_subset hcs (isClosed_tsupport _)
    (closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ))
  by_contra hnot
  have hnb : ψ =ᶠ[nhds x] 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hf0 : fderiv ℝ ψ x = 0 := by rw [hnb.fderiv_eq]; simp
  exact hx (by simp [hf0])

lemma zero_scaledDiskSol (ν κ : ℝ) (σ : ℂ) :
    ScaledDiskSol ν κ σ (fun _ => 0) 0 0 (fun _ => 0) 0 := by
  have h0 : ∀ᵐ x ∂discMeasure, ((0 : DiscScalar) : DiscPoint → ℂ) x = 0 :=
    Lp.coeFn_zero ℂ 2 discMeasure
  have hint_zero : ∀ g : DiscPoint → ℂ, (∫ x, g x * ((0 : DiscScalar) : DiscPoint → ℂ) x ∂discMeasure) = 0 := by
    intro g
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp only [hx, mul_zero, Pi.zero_apply]
  refine ⟨⟨fun _ _ => 0, fun i _ => zero_discD True i⟩,
    ⟨fun _ => 0, fun i => zero_discD True i⟩, ?_, ?_, ?_, ?_⟩
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx; exact hx
  · intro φ _ _ _
    have hL : (∫ x, (fderiv ℝ φ x (Pi.single 0 1) * ((0 : DiscScalar) : DiscPoint → ℂ) x +
        fderiv ℝ φ x (Pi.single 1 1) * ((0 : DiscScalar) : DiscPoint → ℂ) x) ∂discMeasure) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx; simp only [hx, mul_zero, add_zero, Pi.zero_apply]
    have hR : (∫ x, φ x * (Complex.I * (κ : ℂ) * ((0 : DiscScalar) : DiscPoint → ℂ) x) ∂discMeasure) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx; simp only [hx, mul_zero, Pi.zero_apply]
    rw [hL, hR]
  · intro φ hφ da hda
    have hda0 : ∀ i j : Fin 2, (∫ x, fderiv ℝ (φ j) x (Pi.single i 1) * da i j x ∂discMeasure) = 0 := by
      intro i j
      have h1 := hda i j (fun x => fderiv ℝ (φ j) x (Pi.single i 1))
        (((hφ j).1.fderiv_right (by simp)).clm_apply contDiff_const)
        (hasCompactSupport_fderiv_apply (hφ j).2.1 i)
        (Or.inl trivial)
      rw [h1, hint_zero, neg_zero]
    have hterm1 : ∀ j : Fin 2, (∫ x, φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
        (((ν * κ) ^ 2 : ℝ) : ℂ)) * ((0 : DiscScalar) : DiscPoint → ℂ) x) ∂discMeasure) = 0 := fun j =>
      integral_eq_zero_of_ae (by filter_upwards [h0] with x hx; simp only [hx, mul_zero, Pi.zero_apply])
    have hterm3 : ∀ j : Fin 2, (∫ x, fderiv ℝ (φ j) x (Pi.single j 1) * ((0 : DiscScalar) : DiscPoint → ℂ) x ∂discMeasure) = 0 := fun j =>
      hint_zero _
    have hterm4 : ∀ j : Fin 2, (∫ x, φ j x * ((0 : DiscScalar) : DiscPoint → ℂ) x ∂discMeasure) = 0 := fun j =>
      hint_zero _
    simp only [hterm1, hda0, hterm3, hterm4, Finset.sum_const_zero, add_zero, sub_zero]
  · intro φ hφ hcs _ dw hdw
    have hdw0 : ∀ i : Fin 2, (∫ x, fderiv ℝ φ x (Pi.single i 1) * dw i x ∂discMeasure) = 0 := by
      intro i
      have h1 := hdw i (fun x => fderiv ℝ φ x (Pi.single i 1))
        ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
        (hasCompactSupport_fderiv_apply hcs i)
        (Or.inl trivial)
      rw [h1, hint_zero, neg_zero]
    have hL : (∫ x, φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
        (((ν * κ) ^ 2 : ℝ) : ℂ)) * ((0 : DiscScalar) : DiscPoint → ℂ) x -
        2 * ((x 0 : ℂ) * ((0 : DiscScalar) : DiscPoint → ℂ) x + (x 1 : ℂ) * ((0 : DiscScalar) : DiscPoint → ℂ) x) +
        Complex.I * (((ν ^ 2 * κ : ℝ) : ℂ)) * ((0 : DiscScalar) : DiscPoint → ℂ) x) ∂discMeasure) = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [h0] with x hx; simp only [hx, mul_zero, add_zero, sub_zero, Pi.zero_apply])
    have hR : (∫ x, φ x * ((0 : DiscScalar) : DiscPoint → ℂ) x ∂discMeasure) = 0 := hint_zero _
    simp only [hL, hdw0, hR, Finset.sum_const_zero, add_zero]

/-- Concrete smooth nonzero test witness `f(r) = r(1-r)` proving the variational set of
    `dirichletSq n` is nonempty and proving `(n : ℝ) ^ 2 ≤ dirichletSq n` unconditionally! -/
theorem dirichletSq_ge_sq (n : ℕ) : (n : ℝ) ^ 2 ≤ dirichletSq n := by
  let S : Set ℝ := {j : ℝ | ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ f 1 = 0 ∧ (1 ≤ n → f 0 = 0) ∧
    IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
    IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
    (0 < ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2) ∧
    j = (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) /
        (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2)}
  have hne : S.Nonempty := by
    let f : ℝ → ℂ := fun r => ((r * (1 - r) : ℝ) : ℂ)
    have hf_sm : ContDiff ℝ ∞ f :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
    have hf1 : f 1 = 0 := by simp [f]
    have hf0 : f 0 = 0 := by simp [f]
    have hf_norm : ∀ r : ℝ, ‖f r‖ ^ 2 = r ^ 2 * (1 - r) ^ 2 := by
      intro r; simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hf_deriv : ∀ r : ℝ, deriv f r = ((1 - 2 * r : ℝ) : ℂ) := by
      intro r
      have hd : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * r) r := by
        have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - r) + r * (0 - 1)) r :=
          (hasDerivAt_id r).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r))
        convert h1 using 1; ring
      exact (hd.ofReal_comp).deriv
    have hint1 : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      have hc : ContinuousOn (fun r : ℝ => r * (r ^ 2 * (1 - r) ^ 2)) (Set.Icc 0 1) := by fun_prop
      exact (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun r _ => by rw [hf_norm]) measurableSet_Ioo
    have hint2 : IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      have hc : ContinuousOn (fun r : ℝ => r * (1 - 2 * r) ^ 2 + (n : ℝ) ^ 2 * r * (1 - r) ^ 2) (Set.Icc 0 1) := by
        fun_prop
      refine (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun (fun r hr => ?_) measurableSet_Ioo
      rw [hf_deriv, hf_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hr0 : r ≠ 0 := hr.1.ne'
      field_simp [hr0]
    have hpos : 0 < ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2 := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun r => r * ‖f r‖ ^ 2) ∩ Set.Ioo 0 1 := by
          intro r hr
          refine ⟨?_, hr⟩
          rw [Function.mem_support, hf_norm]
          have h1 : 0 < r := hr.1
          have h2 : 0 < 1 - r := sub_pos.mpr hr.2
          positivity
        have hmeas : 0 < volume (Set.Ioo (0 : ℝ) 1) := by simp
        exact lt_of_lt_of_le hmeas (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact mul_nonneg hr.1.le (sq_nonneg _)
      · exact hint1
    exact ⟨_, f, hf_sm, hf1, fun _ => hf0, hint1, hint2, hpos, rfl⟩
  refine le_csInf hne ?_
  rintro j ⟨f, _, _, _, hint1, hint2, hpos, rfl⟩
  rw [le_div_iff₀ hpos]
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hint1.const_mul _) hint2 measurableSet_Ioo fun r hr => ?_
  have hr_pos : 0 < r := hr.1
  have hr_lt1 : r < 1 := hr.2
  have h1 : r ≤ 1 / r := by
    rw [le_div_iff₀ hr_pos]; nlinarith
  have h2 : (n : ℝ) ^ 2 * r ≤ (n : ℝ) ^ 2 / r := by
    rw [div_eq_mul_inv] at h1 ⊢
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h3 : (n : ℝ) ^ 2 * (r * ‖f r‖ ^ 2) ≤ ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 := by
    calc (n : ℝ) ^ 2 * (r * ‖f r‖ ^ 2) = ((n : ℝ) ^ 2 * r) * ‖f r‖ ^ 2 := by ring
      _ ≤ ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h4 : 0 ≤ r * ‖deriv f r‖ ^ 2 := mul_nonneg hr_pos.le (sq_nonneg _)
  linarith

theorem le_sqrt_dirichletSq (n : ℕ) : (n : ℝ) ≤ Real.sqrt (dirichletSq n) := by
  have h := dirichletSq_ge_sq n
  rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
  exact Real.sqrt_le_sqrt h

lemma contour_join_n1 : Contour.join 1 0 = 3 / 8 := by simp [Contour.join, Contour.kSq]

lemma contour_join_n2 : Contour.join 2 0 = 1 / 2 := by simp [Contour.join, Contour.kSq]; norm_num

lemma contour_weight_le_one (n : ℕ) (l t : ℝ) : Contour.weight n l t ≤ 1 := min_le_left _ _

lemma dissipation_n1_l0 : dissipation 0 1 = 578 / 100 := by simp [dissipation]; norm_num

end PipePeakGrowth
