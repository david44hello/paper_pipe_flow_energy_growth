-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Uniform Stokes Regularity (2.1) and Modal Energy Reduction (2.3)--(2.6)

Proves:
- `uniform_stokes_H2`: eq. (2.1), `‖v‖_{H²} ≤ C ‖A v‖₂` uniformly for `Pipe.infinite` and all
  `Pipe.periodic b (hb : 1 ≤ b)`, derived from local slab Stokes regularity and slab covering.
- `modal_energy_from_product`: eqs. (2.4)--(2.5) imply eq. (2.3) when `γ ≤ λ₁ / 4`.
- `modal_high_freq_direct`: high-frequency viscous absorption `ν ((n-1)_+² + ℓ²) ≥ 4` gives (2.3)
  directly, reducing the remaining modes to the box (2.6): `n, ℓ ≤ 3 ν^{-1/2}`.
- `modal_from_transport_subtraction`: eqs. (3.1)--(3.2) for `u = p + v` imply (2.5).
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set Filter
open scoped BigOperators

/-! ## 1. Uniform Stokes `H²` Bound (2.1) from Local Slab Regularity -/

lemma slabH1Sq_nonneg (P : Pipe) (a b : ℝ) (u : Velocity P) : 0 ≤ slabH1Sq P a b u := by
  unfold slabH1Sq slabL2Sq
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

lemma slabL2Sq_nonneg (P : Pipe) (a b : ℝ) (u : Velocity P) : 0 ≤ slabL2Sq P a b u :=
  integral_nonneg fun _ => sq_nonneg _

lemma normGrad_le_of_stokes {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) (P : Pipe) (v g : Velocity P)
    (hS : StokesGraph P v g) :
    normGrad P v ≤ hPDE.lambda1 ^ (-(1 / 2 : ℝ)) * ‖g‖ ∧
    ‖v‖ ≤ hPDE.lambda1⁻¹ * ‖g‖ := by
  have hH10 : InH10 P v := by
    obtain ⟨_, _, d, _, hd, _, _⟩ := hS
    exact ⟨d, hd⟩
  have hP := hPDE.transverse_poincare P v hH10
  have hF := hPDE.stokes_form_bound P v g hS
  have hlam := hPDE.lambda1_pos
  have hG_nn : 0 ≤ normGrad P v := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ ‖v‖ := norm_nonneg _
  have hg_nn : 0 ≤ ‖g‖ := norm_nonneg _
  have hv_bound : ‖v‖ ≤ hPDE.lambda1⁻¹ * ‖g‖ := by
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; positivity
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have h1 : hPDE.lambda1 * ‖v‖ ^ 2 ≤ ‖v‖ * ‖g‖ := le_trans hP hF
      have h2 : hPDE.lambda1 * ‖v‖ ≤ ‖g‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀ hlam]
      linarith
  have hG_bound : normGrad P v ≤ hPDE.lambda1 ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
    have hsq : normGrad P v ^ 2 ≤ (hPDE.lambda1 ^ (-(1 / 2 : ℝ)) * ‖g‖) ^ 2 := by
      have h1 : normGrad P v ^ 2 ≤ hPDE.lambda1⁻¹ * ‖g‖ ^ 2 := by
        calc normGrad P v ^ 2 ≤ ‖v‖ * ‖g‖ := hF
          _ ≤ (hPDE.lambda1⁻¹ * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right hv_bound hg_nn
          _ = hPDE.lambda1⁻¹ * ‖g‖ ^ 2 := by ring
      have hpow : (hPDE.lambda1 ^ (-(1 / 2 : ℝ))) ^ 2 = hPDE.lambda1⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
        norm_num
        rw [Real.rpow_neg_one]
      calc normGrad P v ^ 2 ≤ hPDE.lambda1⁻¹ * ‖g‖ ^ 2 := h1
        _ = (hPDE.lambda1 ^ (-(1 / 2 : ℝ)) * ‖g‖) ^ 2 := by rw [mul_pow, hpow]
    have hrhs_nn : 0 ≤ hPDE.lambda1 ^ (-(1 / 2 : ℝ)) * ‖g‖ := by positivity
    nlinarith [sq_nonneg (normGrad P v - hPDE.lambda1 ^ (-(1 / 2 : ℝ)) * ‖g‖)]
  exact ⟨hG_bound, hv_bound⟩

/-- **Eq. (2.1)**: Uniform Stokes `H²` regularity `‖v‖_{H²} ≤ C ‖A v‖₂` across the infinite pipe
    and every periodic pipe of axial length `b ≥ 1`. -/
theorem uniform_stokes_H2 {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) (hNL : NonlinearPDEInputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Pipe) (v g : Velocity P), StokesGraph P v g →
      normH2 P v ≤ C * ‖g‖ := by
  let C_sq : ℝ := 10 * hNL.C_slab_stokes * (1 + hPDE.lambda1⁻¹ ^ 2 + hPDE.lambda1⁻¹)
  have hlam := hPDE.lambda1_pos
  have hCs := hNL.C_slab_stokes_pos
  have hCsq_pos : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hCsq_pos, ?_⟩
  intro P v g hS
  obtain ⟨_, hv⟩ := normGrad_le_of_stokes hPDE P v g hS
  have hH1_sq : ‖v‖ ^ 2 + ∑ i : Fin 3, ‖weakD1 P v i‖ ^ 2 ≤
      (hPDE.lambda1⁻¹ ^ 2 + hPDE.lambda1⁻¹) * ‖g‖ ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin 3, ‖weakD1 P v i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgrad_sq : ∑ i : Fin 3, ‖weakD1 P v i‖ ^ 2 = normGrad P v ^ 2 := by
      rw [normGrad, Real.sq_sqrt hsum_nn]
    have h1 : ‖v‖ ^ 2 ≤ (hPDE.lambda1⁻¹ * ‖g‖) ^ 2 := by
      have := norm_nonneg v; nlinarith
    have h2 : normGrad P v ^ 2 ≤ hPDE.lambda1⁻¹ * ‖g‖ ^ 2 := by
      have hF := hPDE.stokes_form_bound P v g hS
      calc normGrad P v ^ 2 ≤ ‖v‖ * ‖g‖ := hF
        _ ≤ (hPDE.lambda1⁻¹ * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg g)
        _ = hPDE.lambda1⁻¹ * ‖g‖ ^ 2 := by ring
    rw [hgrad_sq]; nlinarith
  have hH2_sq_bound :
      ‖v‖ ^ 2 + (∑ i : Fin 3, ‖weakD1 P v i‖ ^ 2) +
        (∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 P v i j‖ ^ 2) ≤ C_sq * ‖g‖ ^ 2 := by
    cases P with
    | infinite =>
      have hsum_u := fun u => hNL.slab_sum_infinite u
      have hsum_v := hsum_u v
      have hsum_g := hsum_u g
      have hsum_d1 := fun i => hsum_u (weakD1 .infinite v i)
      have hsum_d2 := fun i j => hsum_u (weakD2 .infinite v i j)
      have htsum_H2 :
          (∑' k : ℤ, slabH2Sq .infinite (k : ℝ) ((k : ℝ) + 1) v) =
            ‖v‖ ^ 2 + (∑ i : Fin 3, ‖weakD1 .infinite v i‖ ^ 2) +
              (∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 .infinite v i j‖ ^ 2) := by
        simp only [slabH2Sq, slabH1Sq]
        have hs1 : Summable (fun k : ℤ => ∑ i : Fin 3, slabL2Sq .infinite (k : ℝ) ((k : ℝ) + 1) (weakD1 .infinite v i)) :=
          summable_sum fun i _ => (hsum_d1 i).1
        have hs2 : Summable (fun k : ℤ => ∑ i : Fin 3, ∑ j : Fin 3, slabL2Sq .infinite (k : ℝ) ((k : ℝ) + 1) (weakD2 .infinite v i j)) :=
          summable_sum fun i _ => summable_sum fun j _ => (hsum_d2 i j).1
        rw [Summable.tsum_add (hsum_v.1.add hs1) hs2, Summable.tsum_add hsum_v.1 hs1,
            Summable.tsum_finsetSum fun i _ => (hsum_d1 i).1,
            Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hsum_d2 i j).1]
        simp_rw [Summable.tsum_finsetSum fun j _ => (hsum_d2 _ j).1, (hsum_v).2.1, (hsum_d1 _).2.1, (hsum_d2 _ _).2.1]
      have hshift_sum : ∀ (u : Velocity .infinite),
          Summable (fun k : ℤ => ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) u) ∧
          (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) u) =
            5 * ‖u‖ ^ 2 := by
        intro u
        have hu := hsum_u u
        have hfin : ∀ k : ℤ,
            (∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) u) =
            (∑ m ∈ Finset.Icc (-2 : ℤ) 2, slabL2Sq .infinite ((k + m : ℤ) : ℝ) (((k + m : ℤ) : ℝ) + 1) u) := by
          intro k
          refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro m hm; refine ⟨k + m, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro j _; congr 1 <;> push_cast <;> ring
        simp_rw [hfin]
        have hs_m : ∀ m : ℤ, Summable (fun k : ℤ => slabL2Sq .infinite ((k + m : ℤ) : ℝ) (((k + m : ℤ) : ℝ) + 1) u) := by
          intro m
          exact (Equiv.addRight m).summable_iff.mpr hu.1
        refine ⟨summable_sum fun m _ => hs_m m, ?_⟩
        rw [Summable.tsum_finsetSum fun m _ => hs_m m]
        have heach : ∀ m : ℤ,
            (∑' k : ℤ, slabL2Sq .infinite ((k + m : ℤ) : ℝ) (((k + m : ℤ) : ℝ) + 1) u) = ‖u‖ ^ 2 := by
          intro m
          rw [← hu.2.1]
          exact Equiv.tsum_eq (Equiv.addRight m) (fun k : ℤ => slabL2Sq .infinite (k : ℝ) ((k : ℝ) + 1) u)
        simp_rw [heach]
        norm_num
      have hterm : ∀ k : ℤ,
          slabH2Sq .infinite (k : ℝ) ((k : ℝ) + 1) v ≤
            hNL.C_slab_stokes *
              ((∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) g) +
               (∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) v) +
               ∑ i : Fin 3, ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) (weakD1 .infinite v i)) := by
        intro k
        have hloc := hNL.local_slab_stokes .infinite v g hS (k : ℝ)
        refine le_trans hloc (mul_le_mul_of_nonneg_left ?_ hCs.le)
        have h1 := hsum_g.2.2 k
        have h2 := hsum_v.2.2 k
        have h3 : (∑ i : Fin 3, slabL2Sq .infinite ((k : ℝ) - 3 / 2) ((k : ℝ) + 5 / 2) (weakD1 .infinite v i)) ≤
            ∑ i : Fin 3, ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) (weakD1 .infinite v i) :=
          Finset.sum_le_sum fun i _ => (hsum_d1 i).2.2 k
        unfold slabH1Sq
        linarith
      have hsL : Summable (fun k : ℤ => slabH2Sq .infinite (k : ℝ) ((k : ℝ) + 1) v) := by
        unfold slabH2Sq slabH1Sq
        exact (hsum_v.1.add (summable_sum fun i _ => (hsum_d1 i).1)).add
          (summable_sum fun i _ => summable_sum fun j _ => (hsum_d2 i j).1)
      have hsR : Summable (fun k : ℤ =>
          hNL.C_slab_stokes *
            ((∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) g) +
             (∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) v) +
             ∑ i : Fin 3, ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) (weakD1 .infinite v i))) :=
        (((hshift_sum g).1.add (hshift_sum v).1).add
          (summable_sum fun i _ => (hshift_sum (weakD1 .infinite v i)).1)).mul_left _
      rw [← htsum_H2]
      calc (∑' k : ℤ, slabH2Sq .infinite (k : ℝ) ((k : ℝ) + 1) v)
          ≤ ∑' k : ℤ, hNL.C_slab_stokes *
              ((∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) g) +
               (∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) v) +
               ∑ i : Fin 3, ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) (weakD1 .infinite v i)) :=
            Summable.tsum_le_tsum hterm hsL hsR
        _ = hNL.C_slab_stokes * (5 * ‖g‖ ^ 2 + 5 * ‖v‖ ^ 2 + 5 * ∑ i : Fin 3, ‖weakD1 .infinite v i‖ ^ 2) := by
            rw [tsum_mul_left]
            congr 1
            rw [Summable.tsum_add ((hshift_sum g).1.add (hshift_sum v).1)
                (summable_sum fun i _ => (hshift_sum (weakD1 .infinite v i)).1),
                Summable.tsum_add (hshift_sum g).1 (hshift_sum v).1,
                Summable.tsum_finsetSum fun i _ => (hshift_sum (weakD1 .infinite v i)).1,
                (hshift_sum g).2, (hshift_sum v).2]
            simp_rw [(hshift_sum _).2, ← Finset.mul_sum]
        _ ≤ C_sq * ‖g‖ ^ 2 := by
            have h5le : 5 * ‖g‖ ^ 2 + 5 * ‖v‖ ^ 2 + 5 * ∑ i : Fin 3, ‖weakD1 .infinite v i‖ ^ 2 ≤
                5 * (1 + hPDE.lambda1⁻¹ ^ 2 + hPDE.lambda1⁻¹) * ‖g‖ ^ 2 := by linarith
            have hnn : 0 ≤ (1 + hPDE.lambda1⁻¹ ^ 2 + hPDE.lambda1⁻¹) * ‖g‖ ^ 2 := by positivity
            dsimp only [C_sq]
            nlinarith
    | periodic b hb =>
      let N := Nat.ceil b
      have hsp := fun u => hNL.slab_sum_periodic b hb u
      have hH2_lo :
          ‖v‖ ^ 2 + (∑ i : Fin 3, ‖weakD1 (.periodic b hb) v i‖ ^ 2) +
            (∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 (.periodic b hb) v i j‖ ^ 2) ≤
          ∑ k : Fin N, slabH2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) v := by
        simp only [slabH2Sq, slabH1Sq, Finset.sum_add_distrib]
        have h1 := (hsp v).1
        have h2 : (∑ i : Fin 3, ‖weakD1 (.periodic b hb) v i‖ ^ 2) ≤
            ∑ k : Fin N, ∑ i : Fin 3, slabL2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) (weakD1 (.periodic b hb) v i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun i _ => (hsp (weakD1 (.periodic b hb) v i)).1
        have h3 : (∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 (.periodic b hb) v i j‖ ^ 2) ≤
            ∑ k : Fin N, ∑ i : Fin 3, ∑ j : Fin 3,
              slabL2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) (weakD2 (.periodic b hb) v i j) := by
          calc (∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 (.periodic b hb) v i j‖ ^ 2)
              ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin N,
                  slabL2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) (weakD2 (.periodic b hb) v i j) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hsp (weakD2 (.periodic b hb) v i j)).1
            _ = ∑ i : Fin 3, ∑ k : Fin N, ∑ j : Fin 3,
                  slabL2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) (weakD2 (.periodic b hb) v i j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin N, ∑ i : Fin 3, ∑ j : Fin 3,
                  slabL2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) (weakD2 (.periodic b hb) v i j) :=
                Finset.sum_comm
        linarith
      have hH2_hi :
          (∑ k : Fin N, slabH2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) v) ≤
            hNL.C_slab_stokes *
              (10 * ‖g‖ ^ 2 + 10 * ‖v‖ ^ 2 + 10 * ∑ i : Fin 3, ‖weakD1 (.periodic b hb) v i‖ ^ 2) := by
        calc (∑ k : Fin N, slabH2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) v)
            ≤ ∑ k : Fin N, hNL.C_slab_stokes *
                (slabL2Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) g +
                 slabH1Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) v) :=
              Finset.sum_le_sum fun k _ => hNL.local_slab_stokes (.periodic b hb) v g hS (k.1 : ℝ)
          _ = hNL.C_slab_stokes *
                ((∑ k : Fin N, slabL2Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) g) +
                 (∑ k : Fin N, slabL2Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) v) +
                 ∑ i : Fin 3, ∑ k : Fin N, slabL2Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) (weakD1 (.periodic b hb) v i)) := by
              rw [← Finset.mul_sum]
              congr 1
              simp only [slabH1Sq, Finset.sum_add_distrib]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
              ring
          _ ≤ hNL.C_slab_stokes *
                (10 * ‖g‖ ^ 2 + 10 * ‖v‖ ^ 2 + 10 * ∑ i : Fin 3, ‖weakD1 (.periodic b hb) v i‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hCs.le
              have hg5 := (hsp g).2
              have hv5 := (hsp v).2
              have hd5 : (∑ i : Fin 3, ∑ k : Fin N, slabL2Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) (weakD1 (.periodic b hb) v i)) ≤
                  10 * ∑ i : Fin 3, ‖weakD1 (.periodic b hb) v i‖ ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_le_sum fun i _ => (hsp (weakD1 (.periodic b hb) v i)).2
              linarith
      have h5 : 10 * ‖g‖ ^ 2 + 10 * ‖v‖ ^ 2 + 10 * ∑ i : Fin 3, ‖weakD1 (.periodic b hb) v i‖ ^ 2 ≤
          10 * (1 + hPDE.lambda1⁻¹ ^ 2 + hPDE.lambda1⁻¹) * ‖g‖ ^ 2 := by linarith
      dsimp only [C_sq]
      nlinarith
  rw [normH2]
  calc Real.sqrt (‖v‖ ^ 2 + (∑ i : Fin 3, ‖weakD1 P v i‖ ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 P v i j‖ ^ 2))
      ≤ Real.sqrt (C_sq * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hH2_sq_bound
    _ = Real.sqrt C_sq * ‖g‖ := by
        rw [Real.sqrt_mul hCsq_pos.le, Real.sqrt_sq (norm_nonneg g)]

/-! ## 2. Modal Energy Reduction (2.4)--(2.6) -/

/-- From the separate supremum and dissipation modal energy inequalities and transverse Poincaré,
    if `0 ≤ γ ≤ λ₁ / 4`, then
    `(1/2) supU² + (1/2) ν gradL2² ≤ (3/2) uIn² + (3/(ν λ₁)) gL2² + 6 wL2 * uzL2`. -/
theorem modal_energy_basic
    {ν γ lam1 : ℝ} (hν : 0 < ν) (_hγ0 : 0 ≤ γ) (hlam : 0 < lam1) (hγ : γ ≤ lam1 / 4)
    (m : ModalData)
    (hE_sup : (1 / 2 : ℝ) * m.supU ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2)
    (hE_grad : ν * m.gradL2 ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2)
    (hP : lam1 * m.uL2 ^ 2 ≤ m.gradL2 ^ 2) :
    (1 / 2 : ℝ) * m.supU ^ 2 + (1 / 2 : ℝ) * ν * m.gradL2 ^ 2 ≤
      (3 / 2 : ℝ) * m.uIn ^ 2 + (3 / (ν * lam1)) * m.gL2 ^ 2 + 6 * m.wL2 * m.uzL2 := by
  have h1 : γ * ν * m.uL2 ^ 2 ≤ (1 / 4 : ℝ) * ν * m.gradL2 ^ 2 := by
    calc γ * ν * m.uL2 ^ 2 ≤ (lam1 / 4) * ν * m.uL2 ^ 2 := by
          have : 0 ≤ ν * m.uL2 ^ 2 := by positivity
          nlinarith
      _ = (1 / 4 : ℝ) * ν * (lam1 * m.uL2 ^ 2) := by ring
      _ ≤ (1 / 4 : ℝ) * ν * m.gradL2 ^ 2 := by nlinarith
  have h2 : m.gL2 * m.uL2 ≤ (1 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 4 : ℝ) * ν * m.gradL2 ^ 2 := by
    have hpos : 0 < ν * lam1 := mul_pos hν hlam
    have hsq : 0 ≤ (m.gL2 / Real.sqrt (ν * lam1) - (1 / 2 : ℝ) * Real.sqrt (ν * lam1) * m.uL2) ^ 2 :=
      sq_nonneg _
    have hrt : Real.sqrt (ν * lam1) ^ 2 = ν * lam1 := Real.sq_sqrt hpos.le
    have hrt_pos : 0 < Real.sqrt (ν * lam1) := Real.sqrt_pos.mpr hpos
    have hAM : m.gL2 * m.uL2 ≤ m.gL2 ^ 2 / (ν * lam1) + (1 / 4 : ℝ) * (ν * lam1) * m.uL2 ^ 2 := by
      have hexp : (m.gL2 / Real.sqrt (ν * lam1) - (1 / 2 : ℝ) * Real.sqrt (ν * lam1) * m.uL2) ^ 2 =
          m.gL2 ^ 2 / (ν * lam1) - m.gL2 * m.uL2 + (1 / 4 : ℝ) * (ν * lam1) * m.uL2 ^ 2 := by
        field_simp [hrt_pos.ne']
        rw [hrt]
        ring
      linarith
    calc m.gL2 * m.uL2 ≤ m.gL2 ^ 2 / (ν * lam1) + (1 / 4 : ℝ) * (ν * lam1) * m.uL2 ^ 2 := hAM
      _ = (1 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 4 : ℝ) * ν * (lam1 * m.uL2 ^ 2) := by ring
      _ ≤ (1 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 4 : ℝ) * ν * m.gradL2 ^ 2 := by nlinarith
  have hgrad : (1 / 2 : ℝ) * ν * m.gradL2 ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + (1 / (ν * lam1)) * m.gL2 ^ 2 + 2 * m.wL2 * m.uzL2 := by linarith
  have h3f : (3 / (ν * lam1)) * m.gL2 ^ 2 = 3 * ((1 / (ν * lam1)) * m.gL2 ^ 2) := by ring
  linarith

/-- Eq. (2.5) implies eq. (2.3) on a single mode when `0 < ν ≤ 1`, `0 ≤ γ ≤ λ₁ / 4`. -/
theorem modal_energy_from_product
    {ν γ lam1 C_p : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hγ0 : 0 ≤ γ) (hlam : 0 < lam1)
    (hγ : γ ≤ lam1 / 4) (hCp : 0 ≤ C_p)
    (m : ModalData)
    (hE_sup : (1 / 2 : ℝ) * m.supU ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2)
    (hE_grad : ν * m.gradL2 ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2)
    (hP : lam1 * m.uL2 ^ 2 ≤ m.gradL2 ^ 2)
    (hW : m.wL2 ≤ C_p * ν⁻¹ * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2))
    (hProd : m.wL2 * m.uzL2 ≤ C_p * ν ^ (-2 : ℝ) * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2) ^ 2) :
    let X := m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2
    m.supU + Real.sqrt ν * m.gradL2 + m.wL2 ≤
      (2 * Real.sqrt (3 + 6 / lam1 + 12 * C_p) + C_p) * ν⁻¹ * X := by
  intro X
  have hX_nn : 0 ≤ X := add_nonneg m.uIn_nn (mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn)
  have hbasic := modal_energy_basic hν hγ0 hlam hγ m hE_sup hE_grad hP
  have hg_pow : (ν ^ (-(1 / 2 : ℝ)) * m.gL2) ^ 2 = ν⁻¹ * m.gL2 ^ 2 := by
    rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num; rw [Real.rpow_neg_one]
  have h1 : m.uIn ^ 2 ≤ X ^ 2 := by
    have : m.uIn ≤ X := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn)
    nlinarith [m.uIn_nn]
  have h2 : ν⁻¹ * m.gL2 ^ 2 ≤ X ^ 2 := by
    rw [← hg_pow]
    have : ν ^ (-(1 / 2 : ℝ)) * m.gL2 ≤ X := le_add_of_nonneg_left m.uIn_nn
    have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * m.gL2 := mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn
    nlinarith
  have hν_inv_ge : 1 ≤ ν⁻¹ := (one_le_inv₀ hν).mpr hν1
  have hν_sq : ν ^ (-2 : ℝ) = (ν⁻¹) ^ 2 := by
    rw [Real.rpow_neg hν.le, inv_pow]; norm_num
  have hsum_sq : m.supU ^ 2 + (Real.sqrt ν * m.gradL2) ^ 2 ≤
      (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hν.le]
    have h3 : (3 / (ν * lam1)) * m.gL2 ^ 2 = (3 / lam1) * (ν⁻¹ * m.gL2 ^ 2) := by
      field_simp [hν.ne', hlam.ne']
    have h4 : X ^ 2 ≤ (ν⁻¹ * X) ^ 2 := by
      have : X ≤ ν⁻¹ * X := by nlinarith
      nlinarith
    have h5 : m.wL2 * m.uzL2 ≤ C_p * (ν⁻¹ * X) ^ 2 := by
      rw [hν_sq] at hProd
      calc m.wL2 * m.uzL2 ≤ C_p * (ν⁻¹) ^ 2 * X ^ 2 := hProd
        _ = C_p * (ν⁻¹ * X) ^ 2 := by ring
    have h6 : (3 / lam1) * (ν⁻¹ * m.gL2 ^ 2) ≤ (3 / lam1) * (ν⁻¹ * X) ^ 2 := by
      have : 0 ≤ 3 / lam1 := by positivity
      nlinarith
    have hring : (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X) ^ 2 =
        3 * (ν⁻¹ * X) ^ 2 + 2 * ((3 / lam1) * (ν⁻¹ * X) ^ 2) + 12 * (C_p * (ν⁻¹ * X) ^ 2) := by ring
    rw [hring]
    linarith [hbasic, h1, h3, h4, h5, h6]
  have hA_nn : 0 ≤ 3 + 6 / lam1 + 12 * C_p := by positivity
  have hsup_grad : m.supU + Real.sqrt ν * m.gradL2 ≤
      2 * Real.sqrt (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X) := by
    have hsq2 : (m.supU + Real.sqrt ν * m.gradL2) ^ 2 ≤
        2 * (m.supU ^ 2 + (Real.sqrt ν * m.gradL2) ^ 2) := by
      nlinarith [sq_nonneg (m.supU - Real.sqrt ν * m.gradL2)]
    have hrhs_sq : (2 * Real.sqrt (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X)) ^ 2 =
        4 * (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn]; ring
    have hprod_nn : 0 ≤ 2 * Real.sqrt (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X) := by positivity
    have hlhs_nn : 0 ≤ m.supU + Real.sqrt ν * m.gradL2 :=
      add_nonneg m.supU_nn (mul_nonneg (Real.sqrt_nonneg _) m.gradL2_nn)
    nlinarith only [hsq2, hsum_sq, hrhs_sq, hprod_nn, hlhs_nn, hA_nn]
  calc m.supU + Real.sqrt ν * m.gradL2 + m.wL2
      ≤ 2 * Real.sqrt (3 + 6 / lam1 + 12 * C_p) * (ν⁻¹ * X) + C_p * ν⁻¹ * X := add_le_add hsup_grad hW
    _ = (2 * Real.sqrt (3 + 6 / lam1 + 12 * C_p) + C_p) * ν⁻¹ * X := by ring

/-- **High-frequency absorption (eq. (2.6))**:
    If `ν ((n-1)_+² + ℓ²) ≥ 4`, then viscous dissipation absorbs `2 W(u) u_z` directly from (2.4).
    Otherwise (for `0 < ν ≤ 1`), `n ≤ 3 ν^{-1/2}` and `ℓ ≤ 3 ν^{-1/2}`. -/
theorem modal_high_freq_or_box
    {n : ℕ} {l ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hl : 0 ≤ l) :
    4 ≤ ν * ((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2) ∨
      ((n : ℝ) ≤ 3 * ν ^ (-(1 / 2 : ℝ)) ∧ l ≤ 3 * ν ^ (-(1 / 2 : ℝ))) := by
  by_cases hhi : 4 ≤ ν * ((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2)
  · exact Or.inl hhi
  · right
    push Not at hhi
    have hsq_rt : (ν ^ (-(1 / 2 : ℝ))) ^ 2 = ν⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num; rw [Real.rpow_neg_one]
    have hrt_ge_one : 1 ≤ ν ^ (-(1 / 2 : ℝ)) := by
      have : (1 : ℝ) ≤ ν⁻¹ := (one_le_inv₀ hν).mpr hν1
      have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hν.le _
      nlinarith
    have hl_sq : l ^ 2 < 4 * ν⁻¹ := by
      have : ν * l ^ 2 < 4 := by
        have hnn : 0 ≤ (if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 := sq_nonneg _
        nlinarith
      rw [mul_comm, ← lt_div_iff₀ hν] at this
      rwa [div_eq_mul_inv] at this
    have hl_le : l ≤ 3 * ν ^ (-(1 / 2 : ℝ)) := by
      have hnn : 0 ≤ 3 * ν ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    have hn_le : (n : ℝ) ≤ 3 * ν ^ (-(1 / 2 : ℝ)) := by
      by_cases hn1 : 1 ≤ n
      · simp [hn1] at hhi
        have h1 : ν * ((n : ℝ) - 1) ^ 2 < 4 := by nlinarith [sq_nonneg l]
        have h2 : ((n : ℝ) - 1) ^ 2 < 4 * ν⁻¹ := by
          rw [mul_comm, ← lt_div_iff₀ hν] at h1
          rwa [div_eq_mul_inv] at h1
        have h3 : (n : ℝ) - 1 ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
          have hnn : 0 ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; linarith
          have hnn2 : 0 ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by positivity
          nlinarith
        linarith
      · have hn0 : n = 0 := by omega
        subst hn0; simp; positivity
    exact ⟨hn_le, hl_le⟩

/-- Direct energy bound (2.3) when `ν ((n-1)_+² + ℓ²) ≥ 4` (high-frequency regime outside (2.6)). -/
theorem modal_high_freq_direct
    {n : ℕ} {l ν γ lam1 : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (_hγ0 : 0 ≤ γ)
    (hlam : 0 < lam1) (hγ : γ ≤ lam1 / 4)
    (hhi : 4 ≤ ν * ((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2))
    (m : ModalData)
    (hE_sup : (1 / 2 : ℝ) * m.supU ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2)
    (hE_grad : ν * m.gradL2 ^ 2 ≤
      (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2)
    (hP : lam1 * m.uL2 ^ 2 ≤ m.gradL2 ^ 2)
    (hPol : ((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2) * m.uL2 ^ 2 ≤ m.gradL2 ^ 2)
    (hWz : m.wL2 ≤ m.uL2 ∧ m.uzL2 ≤ m.uL2) :
    let X := m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2
    m.supU + Real.sqrt ν * m.gradL2 + m.wL2 ≤
      (3 * Real.sqrt (12 + 48 / lam1) + Real.sqrt (1 + 4 / lam1)) * ν⁻¹ * X := by
  intro X
  have hX_nn : 0 ≤ X := add_nonneg m.uIn_nn (mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn)
  have h1 : γ * ν * m.uL2 ^ 2 ≤ (1 / 4 : ℝ) * ν * m.gradL2 ^ 2 := by
    have : 0 ≤ ν * m.uL2 ^ 2 := by positivity
    calc γ * ν * m.uL2 ^ 2 ≤ (lam1 / 4) * ν * m.uL2 ^ 2 := by nlinarith
      _ = (1 / 4 : ℝ) * ν * (lam1 * m.uL2 ^ 2) := by ring
      _ ≤ (1 / 4 : ℝ) * ν * m.gradL2 ^ 2 := by nlinarith
  have h2 : m.gL2 * m.uL2 ≤ (2 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 8 : ℝ) * ν * m.gradL2 ^ 2 := by
    have hpos : 0 < ν * lam1 := mul_pos hν hlam
    have hrt : Real.sqrt (ν * lam1) ^ 2 = ν * lam1 := Real.sq_sqrt hpos.le
    have hrt_pos : 0 < Real.sqrt (ν * lam1) := Real.sqrt_pos.mpr hpos
    have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : 0 ≤ (Real.sqrt 2 * m.gL2 / Real.sqrt (ν * lam1) -
        (1 / (2 * Real.sqrt 2)) * Real.sqrt (ν * lam1) * m.uL2) ^ 2 := sq_nonneg _
    have hAM : m.gL2 * m.uL2 ≤ (2 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 8 : ℝ) * (ν * lam1) * m.uL2 ^ 2 := by
      have hexp : (Real.sqrt 2 * m.gL2 / Real.sqrt (ν * lam1) -
          (1 / (2 * Real.sqrt 2)) * Real.sqrt (ν * lam1) * m.uL2) ^ 2 =
          (2 / (ν * lam1)) * m.gL2 ^ 2 - m.gL2 * m.uL2 + (1 / 8 : ℝ) * (ν * lam1) * m.uL2 ^ 2 := by
        field_simp [hrt_pos.ne', hrt2_pos.ne']
        rw [hrt, hrt2]
        ring
      linarith
    calc m.gL2 * m.uL2 ≤ (2 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 8 : ℝ) * (ν * lam1) * m.uL2 ^ 2 := hAM
      _ = (2 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 8 : ℝ) * ν * (lam1 * m.uL2 ^ 2) := by ring
      _ ≤ (2 / (ν * lam1)) * m.gL2 ^ 2 + (1 / 8 : ℝ) * ν * m.gradL2 ^ 2 := by nlinarith
  have h4u : 4 * m.uL2 ^ 2 ≤ ν * m.gradL2 ^ 2 := by
    calc 4 * m.uL2 ^ 2 ≤ (ν * ((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2)) * m.uL2 ^ 2 :=
          mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      _ = ν * (((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2) * m.uL2 ^ 2) := by ring
      _ ≤ ν * m.gradL2 ^ 2 := mul_le_mul_of_nonneg_left hPol hν.le
  have h3 : 2 * m.wL2 * m.uzL2 ≤ (1 / 2 : ℝ) * ν * m.gradL2 ^ 2 := by
    have hwu : m.wL2 * m.uzL2 ≤ m.uL2 ^ 2 := by
      calc m.wL2 * m.uzL2 ≤ m.uL2 * m.uL2 := mul_le_mul hWz.1 hWz.2 m.uzL2_nn m.uL2_nn
        _ = m.uL2 ^ 2 := by ring
    linarith
  have h16f : (16 / (ν * lam1)) * m.gL2 ^ 2 = 8 * ((2 / (ν * lam1)) * m.gL2 ^ 2) := by ring
  have h32f : (32 / (ν * lam1)) * m.gL2 ^ 2 = 16 * ((2 / (ν * lam1)) * m.gL2 ^ 2) := by ring
  have hgrad_hi : ν * m.gradL2 ^ 2 ≤ 4 * m.uIn ^ 2 + (16 / (ν * lam1)) * m.gL2 ^ 2 := by linarith
  have hsup_hi : m.supU ^ 2 ≤ 8 * m.uIn ^ 2 + (32 / (ν * lam1)) * m.gL2 ^ 2 := by linarith
  have hg_pow : (ν ^ (-(1 / 2 : ℝ)) * m.gL2) ^ 2 = ν⁻¹ * m.gL2 ^ 2 := by
    rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num; rw [Real.rpow_neg_one]
  have hX1 : m.uIn ^ 2 ≤ X ^ 2 := by
    have : m.uIn ≤ X := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn)
    nlinarith [m.uIn_nn]
  have hX2 : ν⁻¹ * m.gL2 ^ 2 ≤ X ^ 2 := by
    rw [← hg_pow]
    have : ν ^ (-(1 / 2 : ℝ)) * m.gL2 ≤ X := le_add_of_nonneg_left m.uIn_nn
    have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * m.gL2 := mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn
    nlinarith
  have hν_inv_ge : 1 ≤ ν⁻¹ := (one_le_inv₀ hν).mpr hν1
  have hX_le : X ≤ ν⁻¹ * X := by nlinarith
  have h16frac : (16 / (ν * lam1)) * m.gL2 ^ 2 = (16 / lam1) * (ν⁻¹ * m.gL2 ^ 2) := by
    field_simp [hν.ne', hlam.ne']
  have h32frac : (32 / (ν * lam1)) * m.gL2 ^ 2 = (32 / lam1) * (ν⁻¹ * m.gL2 ^ 2) := by
    field_simp [hν.ne', hlam.ne']
  have htot : m.supU ^ 2 + (Real.sqrt ν * m.gradL2) ^ 2 ≤ (12 + 48 / lam1) * X ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hν.le]
    have hmul : (48 / lam1) * (ν⁻¹ * m.gL2 ^ 2) ≤ (48 / lam1) * X ^ 2 :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have hring : (12 + 48 / lam1) * X ^ 2 = 12 * X ^ 2 + (48 / lam1) * X ^ 2 := by ring
    have h1632 : (16 / lam1) * (ν⁻¹ * m.gL2 ^ 2) + (32 / lam1) * (ν⁻¹ * m.gL2 ^ 2) =
        (48 / lam1) * (ν⁻¹ * m.gL2 ^ 2) := by ring
    rw [hring]
    linarith [hgrad_hi, hsup_hi, h16frac, h32frac, h1632, hX1, hmul]
  have h4u_bound : m.wL2 ^ 2 ≤ (1 + 4 / lam1) * X ^ 2 := by
    have hwg : m.wL2 ^ 2 ≤ m.uL2 ^ 2 := by nlinarith only [hWz.1, m.wL2_nn, m.uL2_nn]
    have hmul : (16 / lam1) * (ν⁻¹ * m.gL2 ^ 2) ≤ (16 / lam1) * X ^ 2 :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have hring : (4 + 16 / lam1) * X ^ 2 = 4 * ((1 + 4 / lam1) * X ^ 2) := by ring
    have hg4 : ν * m.gradL2 ^ 2 ≤ (4 + 16 / lam1) * X ^ 2 := by
      have hring2 : (4 + 16 / lam1) * X ^ 2 = 4 * X ^ 2 + (16 / lam1) * X ^ 2 := by ring
      rw [hring2]; linarith [hgrad_hi, h16frac, hX1, hmul]
    rw [hring] at hg4
    linarith
  have hX2_le : X ^ 2 ≤ (ν⁻¹ * X) ^ 2 := by nlinarith only [hX_nn, hX_le]
  have hsg : m.supU + Real.sqrt ν * m.gradL2 ≤ 3 * Real.sqrt (12 + 48 / lam1) * (ν⁻¹ * X) := by
    have hA_nn : 0 ≤ 12 + 48 / lam1 := by positivity
    have hsq2 : (m.supU + Real.sqrt ν * m.gradL2) ^ 2 ≤ 2 * (m.supU ^ 2 + (Real.sqrt ν * m.gradL2) ^ 2) := by
      nlinarith only [sq_nonneg (m.supU - Real.sqrt ν * m.gradL2)]
    have hsq3 : (m.supU + Real.sqrt ν * m.gradL2) ^ 2 ≤ (3 * Real.sqrt (12 + 48 / lam1) * (ν⁻¹ * X)) ^ 2 := by
      have hR_sq : (3 * Real.sqrt (12 + 48 / lam1) * (ν⁻¹ * X)) ^ 2 =
          9 * (12 + 48 / lam1) * (ν⁻¹ * X) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn]; ring
      rw [hR_sq]
      nlinarith only [hsq2, htot, hX2_le, hA_nn, sq_nonneg X]
    have hnn1 : 0 ≤ m.supU + Real.sqrt ν * m.gradL2 := add_nonneg m.supU_nn (mul_nonneg (Real.sqrt_nonneg _) m.gradL2_nn)
    have hnn2 : 0 ≤ 3 * Real.sqrt (12 + 48 / lam1) * (ν⁻¹ * X) := by positivity
    nlinarith only [hsq3, hnn1, hnn2]
  have hw_le : m.wL2 ≤ Real.sqrt (1 + 4 / lam1) * (ν⁻¹ * X) := by
    have hB_nn : 0 ≤ 1 + 4 / lam1 := by positivity
    have hsq3 : m.wL2 ^ 2 ≤ (Real.sqrt (1 + 4 / lam1) * (ν⁻¹ * X)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB_nn]
      nlinarith only [h4u_bound, hX2_le, hB_nn]
    have hnn2 : 0 ≤ Real.sqrt (1 + 4 / lam1) * (ν⁻¹ * X) := by positivity
    nlinarith only [hsq3, m.wL2_nn, hnn2]
  calc m.supU + Real.sqrt ν * m.gradL2 + m.wL2
      ≤ 3 * Real.sqrt (12 + 48 / lam1) * (ν⁻¹ * X) + Real.sqrt (1 + 4 / lam1) * (ν⁻¹ * X) :=
        add_le_add hsg hw_le
    _ = (3 * Real.sqrt (12 + 48 / lam1) + Real.sqrt (1 + 4 / lam1)) * ν⁻¹ * X := by ring

/-- **Transport subtraction reduction ((3.1)--(3.2) ⇒ (2.5))**:
    Given `p` obeying (3.1) and `v = u - p` obeying (3.2) with `d = min(√ℓ, 1) ≥ √ν`,
    `u` obeys the product bound (2.5). -/
theorem modal_from_transport_subtraction
    {ν l lam1 C_s C_v : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hl : ν ≤ l) (hlam : 0 < lam1)
    (hCs : 0 ≤ C_s) (hCv : 0 ≤ C_v)
    (m : ModalData)
    (hp : m.supP + Real.sqrt ν * m.gradPL2 ≤ C_s * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2))
    (hp_poinc : m.wPL2 ≤ m.pL2 ∧ m.pzL2 ≤ m.pL2 ∧ lam1 * m.pL2 ^ 2 ≤ m.gradPL2 ^ 2)
    (htri : m.wL2 ≤ m.wPL2 + m.wVL2 ∧ m.uzL2 ≤ m.pzL2 + m.vzL2)
    (hvW : m.wVL2 ≤ C_v * ν⁻¹ * min (Real.sqrt l) 1 * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2))
    (hvZ : m.vzL2 ≤ C_v * ν⁻¹ * (min (Real.sqrt l) 1)⁻¹ * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2)) :
    let X := m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2
    let C_p := (C_s / Real.sqrt lam1 + C_v) ^ 2
    m.wL2 ≤ (C_s / Real.sqrt lam1 + C_v) * ν⁻¹ * X ∧
    m.wL2 * m.uzL2 ≤ C_p * ν ^ (-2 : ℝ) * X ^ 2 := by
  intro X C_p
  have hX_nn : 0 ≤ X := add_nonneg m.uIn_nn (mul_nonneg (Real.rpow_nonneg hν.le _) m.gL2_nn)
  have hrt_nu : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hrt_lam : 0 < Real.sqrt lam1 := Real.sqrt_pos.mpr hlam
  have hpL2 : m.pL2 ≤ (C_s / Real.sqrt lam1) * (Real.sqrt ν)⁻¹ * X := by
    have hgP : Real.sqrt ν * m.gradPL2 ≤ C_s * X := by linarith [m.supP_nn]
    have hpl : Real.sqrt lam1 * m.pL2 ≤ m.gradPL2 := by
      have hsq : (Real.sqrt lam1 * m.pL2) ^ 2 ≤ m.gradPL2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlam.le]; exact hp_poinc.2.2
      nlinarith [mul_nonneg hrt_lam.le m.pL2_nn, m.gradPL2_nn]
    have h1 : Real.sqrt ν * (Real.sqrt lam1 * m.pL2) ≤ C_s * X :=
      le_trans (mul_le_mul_of_nonneg_left hpl hrt_nu.le) hgP
    have hden : 0 < Real.sqrt ν * Real.sqrt lam1 := mul_pos hrt_nu hrt_lam
    have hdiv : m.pL2 ≤ (C_s * X) / (Real.sqrt ν * Real.sqrt lam1) := by
      rw [le_div_iff₀ hden]; linarith
    calc m.pL2 ≤ (C_s * X) / (Real.sqrt ν * Real.sqrt lam1) := hdiv
      _ = (C_s / Real.sqrt lam1) * (Real.sqrt ν)⁻¹ * X := by
          field_simp [hrt_nu.ne', hrt_lam.ne']
  set d := min (Real.sqrt l) 1 with hd_def
  have hd_ge_rt : Real.sqrt ν ≤ d := le_min (Real.sqrt_le_sqrt hl) (Real.sqrt_le_one.mpr hν1)
  have hd_pos : 0 < d := lt_of_lt_of_le hrt_nu hd_ge_rt
  have hd_le_one : d ≤ 1 := min_le_right _ _
  have hrt_inv_le_d : (Real.sqrt ν)⁻¹ ≤ ν⁻¹ * d := by
    have : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hν.le
    rw [inv_eq_one_div, inv_mul_eq_div, div_le_div_iff₀ hrt_nu hν]
    nlinarith [hd_ge_rt]
  have hrt_inv_le_dinv : (Real.sqrt ν)⁻¹ ≤ ν⁻¹ * d⁻¹ := by
    have hd_inv_ge : 1 ≤ d⁻¹ := (one_le_inv₀ hd_pos).mpr hd_le_one
    have : (Real.sqrt ν)⁻¹ ≤ ν⁻¹ * d := hrt_inv_le_d
    have : d ≤ d⁻¹ := le_trans hd_le_one hd_inv_ge
    nlinarith [inv_nonneg.mpr hν.le]
  have hw_d : m.wL2 ≤ (C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d) * X := by
    calc m.wL2 ≤ m.wPL2 + m.wVL2 := htri.1
      _ ≤ m.pL2 + C_v * ν⁻¹ * d * X := add_le_add hp_poinc.1 hvW
      _ ≤ (C_s / Real.sqrt lam1) * (Real.sqrt ν)⁻¹ * X + C_v * ν⁻¹ * d * X := add_le_add hpL2 le_rfl
      _ ≤ (C_s / Real.sqrt lam1) * (ν⁻¹ * d) * X + C_v * ν⁻¹ * d * X := by
          have : 0 ≤ C_s / Real.sqrt lam1 := by positivity
          have : (C_s / Real.sqrt lam1) * (Real.sqrt ν)⁻¹ * X ≤ (C_s / Real.sqrt lam1) * (ν⁻¹ * d) * X := by
            nlinarith [mul_le_mul_of_nonneg_left hrt_inv_le_d this]
          linarith
      _ = (C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d) * X := by ring
  have hz_d : m.uzL2 ≤ (C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d⁻¹) * X := by
    calc m.uzL2 ≤ m.pzL2 + m.vzL2 := htri.2
      _ ≤ m.pL2 + C_v * ν⁻¹ * d⁻¹ * X := add_le_add hp_poinc.2.1 hvZ
      _ ≤ (C_s / Real.sqrt lam1) * (Real.sqrt ν)⁻¹ * X + C_v * ν⁻¹ * d⁻¹ * X := add_le_add hpL2 le_rfl
      _ ≤ (C_s / Real.sqrt lam1) * (ν⁻¹ * d⁻¹) * X + C_v * ν⁻¹ * d⁻¹ * X := by
          have : 0 ≤ C_s / Real.sqrt lam1 := by positivity
          have : (C_s / Real.sqrt lam1) * (Real.sqrt ν)⁻¹ * X ≤ (C_s / Real.sqrt lam1) * (ν⁻¹ * d⁻¹) * X := by
            nlinarith [mul_le_mul_of_nonneg_left hrt_inv_le_dinv this]
          linarith
      _ = (C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d⁻¹) * X := by ring
  have hw_fin : m.wL2 ≤ (C_s / Real.sqrt lam1 + C_v) * ν⁻¹ * X := by
    have : 0 ≤ (C_s / Real.sqrt lam1 + C_v) * ν⁻¹ * X := by positivity
    calc m.wL2 ≤ (C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d) * X := hw_d
      _ = d * ((C_s / Real.sqrt lam1 + C_v) * ν⁻¹ * X) := by ring
      _ ≤ 1 * ((C_s / Real.sqrt lam1 + C_v) * ν⁻¹ * X) := mul_le_mul_of_nonneg_right hd_le_one this
      _ = (C_s / Real.sqrt lam1 + C_v) * ν⁻¹ * X := one_mul _
  have hprod_fin : m.wL2 * m.uzL2 ≤ C_p * ν ^ (-2 : ℝ) * X ^ 2 := by
    have hν_sq : ν ^ (-2 : ℝ) = (ν⁻¹) ^ 2 := by
      rw [Real.rpow_neg hν.le, inv_pow]; norm_num
    rw [hν_sq]
    calc m.wL2 * m.uzL2
        ≤ ((C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d) * X) *
          ((C_s / Real.sqrt lam1 + C_v) * (ν⁻¹ * d⁻¹) * X) :=
          mul_le_mul hw_d hz_d m.uzL2_nn (by positivity)
      _ = C_p * (ν⁻¹) ^ 2 * (d * d⁻¹) * X ^ 2 := by dsimp only [C_p]; ring
      _ = C_p * (ν⁻¹) ^ 2 * X ^ 2 := by rw [mul_inv_cancel₀ hd_pos.ne', mul_one]
  exact ⟨hw_fin, hprod_fin⟩

end PipePeakGrowth
