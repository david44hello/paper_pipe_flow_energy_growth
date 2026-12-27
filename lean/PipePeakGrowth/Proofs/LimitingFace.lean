-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PipePeakGrowth.Defs
public import PipePeakGrowth.Witness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Exclusion for the Limiting Disk Problem (Lemma 5.1)

Proves `lemma_5_1_limit`: for `κ ≥ 0`, `σ ∈ iℝ`, any solution of the limiting disk system (5.1)
vanishes identically (`a = 0 ∧ w = 0`).

All three regimes are proved from Chandler's `0 < l` inputs (`hboxes`, `hstart`, `hderiv`,
`hwall`) and `zeroNonzero` without assuming any limiting (`l = 0`) sign test:
1. `n = 0`: direct contradiction via Chandler §3 / Computation 3.1 (`zeroNonzero`) at `l = 0`.
2. `n ≥ 1`, `κ ≤ 10000`: prove `1/5 ≤ κ` and `n ≤ 34`, extend scalar witnesses `(b₁, u₁)`
   to a sequence `l_k → 0⁺` inside `hboxes`, pass to a single closed box containing `(n, κ, 0, c)`
   by pigeonhole on `Fin 37554`, and apply box separation at `l = 0`.
3. `n ≥ 1`, `κ ≥ 10000`: prove `n³ < 4 κ` and `|c| ≤ 3`, pass `hstart`, `hderiv`, `hwall`
   along `l → 0⁺` to weak inequalities at `l = 0`, prove the leading asymptotic (5.7) directly
   from the Frobenius germ `F₀` and real analyticity of `Contour.first` on `(0, join)`, and
   recover strict positivity at the join via the identity theorem.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open Set Filter ComplexConjugate
open scoped Topology ContDiff

/-! ## 1. Elementary Bounds on `(n, κ, c)` from (5.5)--(5.6) -/

/-- From (5.5) we always have `n³ ≤ 5 κ`, hence `1/5 ≤ κ`; if `κ ≤ 10000` then `n ≤ 34`;
    if `10000 ≤ κ` then `n³ < 4 κ` and `|c| ≤ 3`. -/
lemma limiting_param_bounds
    {n : ℕ} {κ c b1 u1 : ℝ}
    (hn : 1 ≤ n) (hκ : 0 < κ)
    (hb_ge_j : Real.sqrt (dirichletSq n) ≤ b1) (hj_ge_n : (n : ℝ) ≤ Real.sqrt (dirichletSq n))
    (hu1_nn : 0 ≤ u1)
    (hnb : (n : ℝ) * b1 ^ 2 ≤ κ + u1 * b1)
    (hju : dirichletSq n * u1 < 4 * κ)
    (hc_lo : -2 / (n : ℝ) ^ 2 - u1 * b1 / (n * κ) ≤ c)
    (hc_hi : c ≤ 1 + u1 * b1 / (n * κ))
    (hdist : κ * speedDistance c * u1 ≤ 4 * κ) :
    (1 / 5 : ℝ) ≤ κ ∧
    (κ ≤ 10000 → n ≤ 34) ∧
    (10000 ≤ κ → (n : ℝ) ^ 3 < 4 * κ ∧ |c| ≤ 3) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hb_ge_n : (n : ℝ) ≤ b1 := le_trans hj_ge_n hb_ge_j
  have hb1_nn : 0 ≤ b1 := le_trans hn_pos.le hb_ge_n
  have hb_pos : 0 < b1 := lt_of_lt_of_le hn_pos hb_ge_n
  have hj_sq : (n : ℝ) ^ 2 ≤ dirichletSq n := by
    by_cases hjn : dirichletSq n < 0
    · rw [Real.sqrt_eq_zero_of_nonpos hjn.le] at hj_ge_n; linarith
    · push Not at hjn
      calc (n : ℝ) ^ 2 ≤ (Real.sqrt (dirichletSq n)) ^ 2 := by nlinarith only [hn_pos, hj_ge_n]
        _ = dirichletSq n := Real.sq_sqrt hjn
  have hn2u : (n : ℝ) ^ 2 * u1 < 4 * κ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj_sq hu1_nn) hju
  -- Step 1: `n³ ≤ 5 κ`, hence `1/5 ≤ κ`
  have hn3_le : (n : ℝ) ^ 3 ≤ 5 * κ := by
    -- Divide `n * b1² ≤ κ + u1 * b1` by `b1 > 0` to get `n * b1 ≤ κ / b1 + u1 ≤ κ / n + 4 κ / n²`
    have h1 : (n : ℝ) * b1 ≤ κ / b1 + u1 := by
      have hmul : (n : ℝ) * b1 * b1 ≤ (κ / b1 + u1) * b1 := by
        rw [add_mul, div_mul_cancel₀ _ hb_pos.ne']; linarith
      exact le_of_mul_le_mul_right hmul hb_pos
    have h2 : κ / b1 ≤ κ / (n : ℝ) := div_le_div_of_nonneg_left hκ.le hn_pos hb_ge_n
    have h3 : u1 ≤ 4 * κ / (n : ℝ) ^ 2 := (le_div_iff₀ (sq_pos_of_pos hn_pos)).mpr (by linarith)
    have h4 : 4 * κ / (n : ℝ) ^ 2 ≤ 4 * κ / (n : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hn_pos (by nlinarith)
    have h5 : (n : ℝ) ^ 2 ≤ 5 * κ / (n : ℝ) := by
      have hnb1 : (n : ℝ) ^ 2 ≤ (n : ℝ) * b1 := by nlinarith
      have hsum : κ / (n : ℝ) + 4 * κ / (n : ℝ) = 5 * κ / (n : ℝ) := by ring
      linarith
    have h6 := (le_div_iff₀ hn_pos).mp h5
    nlinarith
  have hκ_low : (1 / 5 : ℝ) ≤ κ := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    linarith
  -- Helper: if `n ≥ 35`, then `n³ < 4 * κ` (for any `κ > 0`)!
  have hn35_lt : 35 ≤ n → (n : ℝ) ^ 3 < 4 * κ := by
    intro hn35
    by_contra hle
    push Not at hle
    have hn35r : (35 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn35
    have hu_lt_n : u1 < (n : ℝ) := by
      have : (n : ℝ) ^ 2 * u1 < (n : ℝ) ^ 2 * (n : ℝ) := by nlinarith
      exact lt_of_mul_lt_mul_left this (sq_nonneg _)
    -- From `n * b1² ≤ κ + u1 * b1`: `n * b1² ≤ n³ / 4 + n * b1`, contradiction since `b1 ≥ n ≥ 35`!
    have h1 : (n : ℝ) * b1 ^ 2 ≤ (n : ℝ) ^ 3 / 4 + (n : ℝ) * b1 := by
      have : u1 * b1 ≤ (n : ℝ) * b1 := mul_le_mul_of_nonneg_right hu_lt_n.le hb_pos.le
      linarith
    have h2 : (n : ℝ) ^ 3 / 4 ≤ (n : ℝ) * b1 ^ 2 / 4 := by
      have : (n : ℝ) ^ 2 ≤ b1 ^ 2 := by nlinarith
      nlinarith
    -- `(3/4) n b1² ≤ n b1 ⇒ (3/4) b1 ≤ 1 ⇒ b1 ≤ 4/3`, contradicting `b1 ≥ n ≥ 35`!
    nlinarith
  refine ⟨hκ_low, ?_, ?_⟩
  · intro hκ_le
    by_contra hgt
    push Not at hgt
    have hn35 : 35 ≤ n := by omega
    have hlt := hn35_lt hn35
    have hn35r : (35 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn35
    have h35 : (42875 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    linarith
  · intro hκ_ge
    have hn3_lt : (n : ℝ) ^ 3 < 4 * κ := by
      by_cases hn35 : 35 ≤ n
      · exact hn35_lt hn35
      · have hn34 : (n : ℝ) ≤ 34 := by exact_mod_cast (by omega : n ≤ 34)
        have : (n : ℝ) ^ 3 ≤ 39304 := by nlinarith
        linarith
    have hc_abs : |c| ≤ 3 := by
      by_contra hc_gt
      push Not at hc_gt
      have hsd : 2 ≤ speedDistance c := by
        unfold speedDistance
        rcases lt_or_ge c 0 with hc0 | hc0
        · rw [abs_of_neg hc0] at hc_gt
          exact le_trans (by linarith) (le_trans (le_max_left (-c) (c - 1)) (le_max_right 0 _))
        · rw [abs_of_nonneg hc0] at hc_gt
          exact le_trans (by linarith) (le_trans (le_max_right (-c) (c - 1)) (le_max_right 0 _))
      have hu2 : u1 ≤ 2 := by
        have h1 : κ * (2 * u1) ≤ κ * (speedDistance c * u1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsd hu1_nn) hκ.le
        have h2 : 2 * u1 ≤ 4 := by
          have : κ * (2 * u1) ≤ κ * 4 := by linarith
          exact le_of_mul_le_mul_left this hκ
        linarith
      have hb_le : b1 ≤ 1 + Real.sqrt (κ + 1) := by
        have h1 : b1 ^ 2 ≤ κ + 2 * b1 := by
          have hnb' : b1 ^ 2 ≤ (n : ℝ) * b1 ^ 2 := by nlinarith
          have hu' : u1 * b1 ≤ 2 * b1 := by nlinarith
          linarith
        have h2 : (b1 - 1) ^ 2 ≤ (Real.sqrt (κ + 1)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]; linarith
        have hrt_nn : 0 ≤ Real.sqrt (κ + 1) := Real.sqrt_nonneg _
        nlinarith [sq_nonneg ((b1 - 1) - Real.sqrt (κ + 1))]
      have hratio : u1 * b1 / ((n : ℝ) * κ) ≤ 1 := by
        rw [div_le_one (mul_pos hn_pos hκ)]
        have hrt_le : Real.sqrt (κ + 1) ≤ κ / 4 := by
          have hsq : (Real.sqrt (κ + 1)) ^ 2 ≤ (κ / 4) ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]; nlinarith
          have hnn1 : 0 ≤ Real.sqrt (κ + 1) := Real.sqrt_nonneg _
          nlinarith only [hsq, hnn1, hκ_ge]
        have h1 : u1 * b1 ≤ 2 * (1 + κ / 4) := by nlinarith
        have h2 : 2 * (1 + κ / 4) ≤ κ := by linarith
        have h3 : κ ≤ (n : ℝ) * κ := by nlinarith
        linarith
      have h2n : 2 / (n : ℝ) ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]; nlinarith
      have h2n_neg : -2 ≤ -2 / (n : ℝ) ^ 2 := by rw [neg_div]; linarith [h2n]
      have hc_l : -3 ≤ c := by linarith
      have hc_u : c ≤ 2 := by linarith
      have : |c| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    exact ⟨hn3_lt, hc_abs⟩

/-! ## 2. Bounded `κ ≤ 10000`: Witness Extension to `hboxes` and Closed-Box Limit -/

/-- Extends the `l = 0` scalar witnesses `(b₁, u₁)` to a sequence `l_k → 0⁺` satisfying all
    premises of `hboxes`, extracts a single box covering `(n, κ, 0, c)` by pigeonhole, and
    contradicts `q₀ matchPoint ≠ 0`. -/
lemma bounded_kappa_contradiction
    (hCh : ChandlerInputs)
    {n : ℕ} {κ c b1 u1 : ℝ} {q₀ : ℂ → SixState}
    (hn : 1 ≤ n) (hκ : 0 < κ) (hκ_le : κ ≤ 10000)
    (hb_ge_j : Real.sqrt (dirichletSq n) ≤ b1) (hj_ge_n : (n : ℝ) ≤ Real.sqrt (dirichletSq n))
    (hu1_nn : 0 ≤ u1)
    (hnb : (n : ℝ) * b1 ^ 2 ≤ κ + u1 * b1)
    (hju : dirichletSq n * u1 < 4 * κ)
    (hc_lo : -2 / (n : ℝ) ^ 2 - u1 * b1 / (n * κ) ≤ c)
    (hc_hi : c ≤ 1 + u1 * b1 / (n * κ))
    (hdist : κ * speedDistance c * u1 ≤ 4 * κ)
    (hq0_mem : q₀ matchPoint ∈ regularPlane n 0 κ c ∩ wallPlane n 0 κ c)
    (hq0_ne : q₀ matchPoint ≠ 0) : False := by
  obtain ⟨hκ_low, hn34_fn, _⟩ :=
    limiting_param_bounds hn hκ hb_ge_j hj_ge_n hu1_nn hnb hju hc_lo hc_hi hdist
  have hn34 : n ≤ 34 := hn34_fn hκ_le
  have hn35 : n ≤ 35 := le_trans hn34 (by norm_num)
  have hκ_bin : (5764607523034235 / 576460752303423488 : ℝ) ≤ κ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_ge_n : (n : ℝ) ≤ b1 := le_trans hj_ge_n hb_ge_j
  have hb1_nn : 0 ≤ b1 := le_trans hn_pos.le hb_ge_n
  have hj_le_b : dirichletSq n ≤ b1 ^ 2 := by
    by_cases hjn : dirichletSq n < 0
    · linarith [sq_nonneg b1]
    · push Not at hjn
      calc dirichletSq n = (Real.sqrt (dirichletSq n)) ^ 2 := (Real.sq_sqrt hjn).symm
        _ ≤ b1 ^ 2 := by nlinarith only [Real.sqrt_nonneg (dirichletSq n), hb_ge_j]
  obtain ⟨boxes, hcov, hsep⟩ := hCh.hboxes
  -- Pick `l_base > 0` small enough that all `l ∈ (0, l_base]` meet the `hboxes` premises
  let gap : ℝ := 4 * κ - dirichletSq n * u1
  have hgap_pos : 0 < gap := sub_pos.mpr hju
  let D_n : ℝ := 1 + max (578 / 100 : ℝ) (((n : ℝ) - 1) ^ 2)
  have hDn_pos : 0 < D_n := by positivity
  let l_base : ℝ := min (1 / 2) (min (κ / 100) (min (κ / D_n) (Real.sqrt (gap / (u1 + 1)))))
  have hl_base_pos : 0 < l_base := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  -- For every `k : ℕ`, `l_k = l_base / (k + 1)` is covered by some box `idx k : Fin 37554`
  have hcover_k : ∀ k : ℕ, ∃ i : Fin 37554, (boxes i).contains n κ ((l_base / ((k : ℝ) + 1)) ^ 2) c := by
    intro k
    let l : ℝ := l_base / ((k : ℝ) + 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hl_pos : 0 < l := div_pos hl_base_pos (by linarith)
    have hl_le_base : l ≤ l_base := div_le_self hl_base_pos.le hk1
    have hl_half : l ≤ 1 / 2 := le_trans hl_le_base (min_le_left _ _)
    have hl_k100 : l ≤ κ / 100 := le_trans hl_le_base (le_trans (min_le_right _ _) (min_le_left _ _))
    have hl_kDn : l ≤ κ / D_n :=
      le_trans hl_le_base (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hl_gap : l ≤ Real.sqrt (gap / (u1 + 1)) :=
      le_trans hl_le_base (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h81 : 81 * l < κ := by linarith [hl_k100, hκ]
    have hl3 : l ^ 3 ≤ κ := by
      have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl_pos, hl_half]
      have : l ^ 3 ≤ l := by nlinarith [hl_pos, hl2]
      linarith [hl_k100, hκ]
    have hdiss : l * dissipation l (n : ℤ) ≤ κ := by
      have hd_le : dissipation l (n : ℤ) ≤ D_n := by
        unfold dissipation
        have hnat : ((n : ℤ).natAbs : ℝ) = (n : ℝ) := by simp
        rw [hnat]
        dsimp only [D_n]
        nlinarith [hl_half]
      calc l * dissipation l (n : ℤ) ≤ l * D_n := mul_le_mul_of_nonneg_left hd_le hl_pos.le
        _ ≤ (κ / D_n) * D_n := mul_le_mul_of_nonneg_right hl_kDn hDn_pos.le
        _ = κ := div_mul_cancel₀ _ hDn_pos.ne'
    let A : ℝ := 4 * κ + 4 * l ^ 2 * b1 / (n : ℝ)
    have hA_ge : 4 * κ ≤ A := by
      dsimp only [A]
      have : 0 ≤ 4 * l ^ 2 * b1 / (n : ℝ) := by positivity
      linarith
    have hju_l : (dirichletSq n + l ^ 2) * u1 ≤ A := by
      have hl2 : l ^ 2 ≤ gap / (u1 + 1) := by
        calc l ^ 2 ≤ (Real.sqrt (gap / (u1 + 1))) ^ 2 := by nlinarith only [hl_pos, hl_gap]
          _ = gap / (u1 + 1) := Real.sq_sqrt (by positivity)
      have hl2u : l ^ 2 * u1 ≤ gap := by
        have h1 : l ^ 2 * (u1 + 1) ≤ gap := (le_div_iff₀ (by linarith)).mp hl2
        nlinarith [sq_nonneg l]
      dsimp only [gap] at hl2u
      linarith
    have hnj_l : (n : ℝ) ^ 2 * dirichletSq n ≤ ((n : ℝ) ^ 2 + l ^ 2) * b1 ^ 2 := by
      have h1 : (n : ℝ) ^ 2 * dirichletSq n ≤ (n : ℝ) ^ 2 * b1 ^ 2 :=
        mul_le_mul_of_nonneg_left hj_le_b (sq_nonneg _)
      have h2 : 0 ≤ l ^ 2 * b1 ^ 2 := by positivity
      linarith
    have hc_hi_l : c ≤ 1 + (if n = 1 then (1 / 16 : ℝ) else 0) + u1 * b1 / ((n : ℝ) * κ) := by
      have : 0 ≤ (if n = 1 then (1 / 16 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    have hdist_l : 0 < speedDistance c →
        κ * speedDistance c * u1 ≤ A + (l / (n : ℝ)) * Real.sqrt (A * u1) := by
      intro _
      have : 0 ≤ (l / (n : ℝ)) * Real.sqrt (A * u1) := by positivity
      linarith
    exact hcov n l κ c b1 u1 A hn hn35 hl_pos hκ_bin hκ_le h81 hl3 hdiss
      hb_ge_n hu1_nn rfl hnb hju_l hnj_l hc_lo hc_hi_l hdist_l
  choose idx hidx using hcover_k
  -- Pigeonhole on `Fin 37554`: some box `i₀` contains infinitely many `k`
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  have hbox0 : (boxes i₀).contains n κ (0 ^ 2) c := by
    obtain ⟨k0, hk0⟩ := hi₀_inf.nonempty
    have hmem0 := hidx k0
    rw [hk0] at hmem0
    refine ⟨hmem0.1, hmem0.2.1, ?_, hmem0.2.2.2⟩
    rw [zero_pow two_ne_zero]
    constructor
    · -- `(boxes i₀).Lmin ≤ 0`
      by_contra hpos
      push Not at hpos
      -- Pick `k` in the infinite fiber with `(l_base / (k + 1))² < (boxes i₀).Lmin`
      let K_nat : ℕ := Nat.ceil (l_base / Real.sqrt ((boxes i₀).Lmin)) + 1
      have hsub : (idx ⁻¹' {i₀} \ (Finset.range K_nat : Set ℕ)).Nonempty :=
        (Set.Infinite.sdiff (Set.infinite_coe_iff.mp hi₀_inf) (Finset.finite_toSet _)).nonempty
      obtain ⟨k, hk_fib, hk_ge⟩ := hsub
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hk_ge
      have hmemk := hidx k
      rw [show idx k = i₀ from hk_fib] at hmemk
      have hLmin_le := hmemk.2.2.1.1
      have hrt_pos : 0 < Real.sqrt (boxes i₀).Lmin := Real.sqrt_pos.mpr hpos
      have hk_gt : l_base / Real.sqrt (boxes i₀).Lmin < (k : ℝ) + 1 := by
        have h1 : (K_nat : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
        have h2 : l_base / Real.sqrt (boxes i₀).Lmin ≤ (Nat.ceil (l_base / Real.sqrt (boxes i₀).Lmin) : ℝ) :=
          Nat.le_ceil _
        dsimp only [K_nat] at h1
        push_cast at h1
        linarith
      have hlt : l_base / ((k : ℝ) + 1) < Real.sqrt (boxes i₀).Lmin := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have h1 := (div_lt_iff₀ hrt_pos).mp hk_gt
        linarith
      have hsq : (l_base / ((k : ℝ) + 1)) ^ 2 < (boxes i₀).Lmin := by
        have hnn : 0 ≤ l_base / ((k : ℝ) + 1) := by positivity
        have hrt_sq : (Real.sqrt (boxes i₀).Lmin) ^ 2 = (boxes i₀).Lmin := Real.sq_sqrt hpos.le
        nlinarith only [hlt, hnn, hrt_pos, hrt_sq]
      linarith
    · -- `0 ≤ (boxes i₀).Lmax`
      exact le_trans (sq_nonneg _) hmem0.2.2.1.2
  exact hq0_ne (hsep i₀ n 0 κ c le_rfl hbox0 (q₀ matchPoint) hq0_mem)

/-! ## 3. Large `κ ≥ 10000`: Leading Asymptotic (5.7), Real Analyticity, and Limit Contradiction -/

/-- Exact join agreement at `l = 0`: `Contour.second n 0 κ c q (Contour.join n 0) = Contour.first n 0 κ c q (Contour.join n 0)`. -/
lemma contour_agreement_l0 (n : ℕ) (κ c : ℝ) (q : ℂ → SixState) :
    Contour.second n 0 κ c q (Contour.join n 0) = Contour.first n 0 κ c q (Contour.join n 0) := by
  have hy0_pos : 0 < 1 - Contour.join n 0 := by
    unfold Contour.join Contour.kSq; split_ifs <;> norm_num
  have hDsq : Contour.mSq n 0 (Contour.join n 0) *
      (((1 - Contour.join n 0) + |c|) / ((1 - Contour.join n 0) + |c|)) *
      (2 / 5 + 38 / 5 * (Real.sqrt ((1 - Contour.join n 0) / (1 - Contour.join n 0))) ^ 3) ^ 2 =
      64 * Contour.mSq n 0 (Contour.join n 0) := by
    have h1 : ((1 - Contour.join n 0) + |c|) / ((1 - Contour.join n 0) + |c|) = 1 :=
      div_self (by linarith [abs_nonneg c])
    have h2 : (1 - Contour.join n 0) / (1 - Contour.join n 0) = 1 := div_self hy0_pos.ne'
    rw [h1, h2, Real.sqrt_one]; ring
  unfold Contour.second Contour.first
  simp only [sub_self, hDsq]
  split_ifs with hK hK10000
  · have hj : Contour.join n 0 = 1 / 2 := by unfold Contour.join; simp [hK]
    have htau : Contour.tau n 0 = 33 / 20 := by unfold Contour.tau; simp [hK]
    rw [hj, htau]
    congr 1 <;> norm_num
  · have hj : Contour.join n 0 = 1 / 2 := by unfold Contour.join; simp [hK]
    have htau : Contour.tau n 0 = 33 / 20 := by unfold Contour.tau; simp [hK]
    rw [hj, htau]
    congr 1 <;> norm_num
  · have hj : Contour.join n 0 = 3 / 8 := by unfold Contour.join; simp [hK]
    have hdiv : (1 - (3 / 8 : ℝ)) / (1 - (3 / 8 : ℝ)) = 1 := div_self (by norm_num)
    have hcorr : ∀ i : ℕ, Contour.correction i c (1 - 3 / 8) 0 = 0 := by
      intro i; simp [Contour.correction, Contour.bern]
    rw [hj]
    simp only [hdiv, sub_self, hcorr, zero_div, add_zero, mul_zero, Complex.ofReal_zero]
    congr 1; norm_num
    ring

/-- At `l = 0` and `t ∈ (0, join n 0)`, `path n 0 t = t * (1 + i * eta n 0)` has `0 < Re` and `0 < Im`. -/
lemma path_l0_first {n : ℕ} {t : ℝ} (ht : t ≤ Contour.join n 0) :
    Contour.path n 0 t = (t : ℂ) * (1 + Complex.I * (Contour.eta n 0 : ℂ)) := by
  have hle : Contour.eta n 0 * t ≤ 9 / 25 * (1 - t) := by
    unfold Contour.eta Contour.join Contour.kSq at *
    split_ifs at ht ⊢ <;> linarith
  unfold Contour.path
  rw [min_eq_left hle, Complex.ofReal_mul]
  ring

/-- Quadratic homogeneity of `Contour.evaluate`: scaling `u` by `α : ℂ` scales `evaluate` by `‖α‖²`. -/
lemma evaluate_smul (κ f D p : ℝ) (o : ℂ) (e : ℝ) (ρ R C μ α : ℂ) (u : SixState) :
    Contour.evaluate κ f D p o e ρ R C μ (α • u) =
      ‖α‖ ^ 2 * Contour.evaluate κ f D p o e ρ R C μ u := by
  unfold Contour.evaluate
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ a b : ℂ, α * a - b * (α * u 2) = α * (a - b * u 2) := fun a b => by ring
  have h2 : ∀ a b : ℂ, α * a - b * (α * u 5) = α * (a - b * u 5) := fun a b => by ring
  -- Factor `α` out of `A, B, A₁, B₁, z, w, f₀, f₂, f₁, f₃`
  have hA : α * u 0 - R * (α * u 2) = α * (u 0 - R * u 2) := by ring
  have hB : α * u 1 - (-R * (2 - ρ)) * (α * u 2) = α * (u 1 - (-R * (2 - ρ)) * u 2) := by ring
  have hA1 : α * u 3 - R * (α * u 5) = α * (u 3 - R * u 5) := by ring
  have hB1 : α * u 4 - (-R * (2 - ρ)) * (α * u 5) = α * (u 4 - (-R * (2 - ρ)) * u 5) := by ring
  rw [hA, hB, hA1, hB1]
  set A0 := u 0 - R * u 2
  set B0 := u 1 - (-R * (2 - ρ)) * u 2
  set A1 := u 3 - R * u 5
  set B1 := u 4 - (-R * (2 - ρ)) * u 5
  have hz : (α * u 2 - C * (α * B0 + ρ * (α * A0))) * (Real.sqrt κ : ℂ) =
      α * ((u 2 - C * (B0 + ρ * A0)) * (Real.sqrt κ : ℂ)) := by ring
  have hw : (α * u 5 - C * (α * B1 + ρ * (α * A1))) * (Real.sqrt κ : ℂ) =
      α * ((u 5 - C * (B1 + ρ * A1)) * (Real.sqrt κ : ℂ)) := by ring
  have hf0 : α * A0 + α * A1 * μ = α * (A0 + A1 * μ) := by ring
  have hf2 : α * A0 - α * A1 * μ = α * (A0 - A1 * μ) := by ring
  rw [hz, hw, hf0, hf2]
  have hf1 : α * B0 + α * B1 * μ - ρ * (α * (A0 - A1 * μ)) / 4 =
      α * (B0 + B1 * μ - ρ * (A0 - A1 * μ) / 4) := by ring
  have hf3 : α * B0 - α * B1 * μ - ρ * (α * (A0 + A1 * μ)) / 4 =
      α * (B0 - B1 * μ - ρ * (A0 + A1 * μ) / 4) := by ring
  rw [hf1, hf3]
  set z0 := (u 2 - C * (B0 + ρ * A0)) * (Real.sqrt κ : ℂ)
  set w0 := (u 5 - C * (B1 + ρ * A1)) * (Real.sqrt κ : ℂ)
  simp only [norm_mul, mul_pow]
  have hre : (conj (α * z0) * o * (α * w0)).re = ‖α‖ ^ 2 * (conj z0 * o * w0).re := by
    have hmul : conj (α * z0) * o * (α * w0) = ((‖α‖ ^ 2 : ℝ) : ℂ) * (conj z0 * o * w0) := by
      rw [map_mul (starRingEnd ℂ) α z0]
      have hconj : conj α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc conj α * conj z0 * o * (α * w0) = (conj α * α) * (conj z0 * o * w0) := by ring
        _ = ((‖α‖ ^ 2 : ℝ) : ℂ) * (conj z0 * o * w0) := by rw [hconj]
    rw [hmul, Complex.re_ofReal_mul]
  rw [hre]
  ring

/-- Helper: `Tendsto` for `Contour.evaluate` without deeply nested product tuples. -/
private lemma tendsto_evaluate {α : Type*} {F : Filter α} {κ : ℝ}
    {f D p : α → ℝ} {o : α → ℂ} {e : α → ℝ} {ρ R C μ : α → ℂ} {u : α → SixState}
    {f₀ D₀ p₀ : ℝ} {o₀ : ℂ} {e₀ : ℝ} {ρ₀ R₀ C₀ μ₀ : ℂ} {u₀ : SixState}
    (hf : Tendsto f F (𝓝 f₀)) (hD : Tendsto D F (𝓝 D₀)) (hp : Tendsto p F (𝓝 p₀))
    (ho : Tendsto o F (𝓝 o₀)) (he : Tendsto e F (𝓝 e₀)) (hρ : Tendsto ρ F (𝓝 ρ₀))
    (hR : Tendsto R F (𝓝 R₀)) (hC : Tendsto C F (𝓝 C₀)) (hμ : Tendsto μ F (𝓝 μ₀))
    (hu : Tendsto u F (𝓝 u₀)) :
    Tendsto (fun x => Contour.evaluate κ (f x) (D x) (p x) (o x) (e x) (ρ x) (R x) (C x) (μ x) (u x))
      F (𝓝 (Contour.evaluate κ f₀ D₀ p₀ o₀ e₀ ρ₀ R₀ C₀ μ₀ u₀)) := by
  unfold Contour.evaluate
  have hu_i : ∀ i : Fin 6, Tendsto (fun x => u x i) F (𝓝 (u₀ i)) :=
    fun i => (continuous_apply i).continuousAt.tendsto.comp hu
  have hS := hR.neg.mul ((tendsto_const_nhds (x := (2 : ℂ))).sub hρ)
  have hA := (hu_i 0).sub (hR.mul (hu_i 2))
  have hB := (hu_i 1).sub (hS.mul (hu_i 2))
  have hA1 := (hu_i 3).sub (hR.mul (hu_i 5))
  have hB1 := (hu_i 4).sub (hS.mul (hu_i 5))
  have hz := ((hu_i 2).sub (hC.mul (hB.add (hρ.mul hA)))).mul (tendsto_const_nhds (x := (Real.sqrt κ : ℂ)))
  have hw := ((hu_i 5).sub (hC.mul (hB1.add (hρ.mul hA1)))).mul (tendsto_const_nhds (x := (Real.sqrt κ : ℂ)))
  have hf0 := hA.add (hA1.mul hμ)
  have hf2 := hA.sub (hA1.mul hμ)
  have hf1 := (hB.add (hB1.mul hμ)).sub ((hρ.mul hf2).div_const 4)
  have hf3 := (hB.sub (hB1.mul hμ)).sub ((hρ.mul hf0).div_const 4)
  have hconjz := Complex.continuous_conj.continuousAt.tendsto.comp hz
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ((hconjz.mul ho).mul hw)
  have ht1 := hD.mul ((((tendsto_const_nhds (x := (16 : ℝ))).mul (hf0.norm.pow 2)).add (hf1.norm.pow 2)).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (9 : ℝ))).mul hf)).mul
      (((tendsto_const_nhds (x := (16 : ℝ))).mul (hf2.norm.pow 2)).add (hf3.norm.pow 2))))
  have ht2 := ((hp.mul (hz.norm.pow 2)).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hre)).add (he.mul (hw.norm.pow 2))
  exact ht1.add ht2

set_option maxHeartbeats 600000 in
/-- **Eq. (5.7) proved directly from the Frobenius germ `F₀`!**
    At `l = 0`, `lim_{t ↓ 0} Contour.first n 0 κ c q₀ t / ‖path n 0 t‖^n` equals
    `(100 / (64 n²)) * (64 ‖v₀ 0‖² + 4 ‖v₀ 1‖²) + κ * (26/10 - 15/10 * f) * ‖v₀ 2‖² > 0`. -/
theorem contour_first_asymptotic_pos
    {n : ℕ} {κ c : ℝ} {q₀ F₀ : ℂ → SixState} {v₀ : Fin 3 → ℂ}
    (hn : 1 ≤ n) (hκ : 0 < κ) (hv₀ : v₀ ≠ 0)
    (hF₀_an : AnalyticAt ℂ F₀ 0)
    (hF₀_0 : F₀ 0 = ![v₀ 0, v₀ 1, v₀ 2, (n : ℂ) * v₀ 0, (n : ℂ) * v₀ 1, (n : ℂ) * v₀ 2])
    (hgerm : ∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → q₀ x = (csqrt x) ^ n • F₀ x) :
    let L := (100 / (64 * (n : ℝ) ^ 2)) * (64 * ‖v₀ 0‖ ^ 2 + 4 * ‖v₀ 1‖ ^ 2) +
      κ * (26 / 10 - 15 / 10 * Contour.weight n 0 0) * ‖v₀ 2‖ ^ 2
    0 < L ∧
    Tendsto (fun t : ℝ => Contour.first n 0 κ c q₀ t / ‖Contour.path n 0 t‖ ^ n) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_pos : 0 < L := by
    have hf_le : Contour.weight n 0 0 ≤ 1 := min_le_left _ _
    have hcoeff : (11 / 10 : ℝ) ≤ 26 / 10 - 15 / 10 * Contour.weight n 0 0 := by linarith
    have hnotall : ‖v₀ 0‖ ^ 2 + ‖v₀ 1‖ ^ 2 + ‖v₀ 2‖ ^ 2 > 0 := by
      by_contra hle
      push Not at hle
      have h0 : v₀ 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v₀ 0‖, sq_nonneg ‖v₀ 1‖, sq_nonneg ‖v₀ 2‖])
      have h1 : v₀ 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v₀ 0‖, sq_nonneg ‖v₀ 1‖, sq_nonneg ‖v₀ 2‖])
      have h2 : v₀ 2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v₀ 0‖, sq_nonneg ‖v₀ 1‖, sq_nonneg ‖v₀ 2‖])
      apply hv₀; ext i; fin_cases i <;> assumption
    dsimp only [L]
    have h1 : 0 < 100 / (64 * (n : ℝ) ^ 2) := by positivity
    have h2 : 0 < κ * (26 / 10 - 15 / 10 * Contour.weight n 0 0) := by nlinarith
    let cmin : ℝ := min (100 / (64 * (n : ℝ) ^ 2) * 4) (κ * (26 / 10 - 15 / 10 * Contour.weight n 0 0))
    have hcmin_pos : 0 < cmin := lt_min (by positivity) h2
    have hge : cmin * (‖v₀ 0‖ ^ 2 + ‖v₀ 1‖ ^ 2 + ‖v₀ 2‖ ^ 2) ≤
        100 / (64 * (n : ℝ) ^ 2) * (64 * ‖v₀ 0‖ ^ 2 + 4 * ‖v₀ 1‖ ^ 2) +
          κ * (26 / 10 - 15 / 10 * Contour.weight n 0 0) * ‖v₀ 2‖ ^ 2 := by
      have hm1 : cmin ≤ 100 / (64 * (n : ℝ) ^ 2) * 4 := min_le_left _ _
      have hm2 : cmin ≤ κ * (26 / 10 - 15 / 10 * Contour.weight n 0 0) := min_le_right _ _
      nlinarith [sq_nonneg ‖v₀ 0‖, sq_nonneg ‖v₀ 1‖, sq_nonneg ‖v₀ 2‖]
    linarith [mul_pos hcmin_pos hnotall]
  refine ⟨hL_pos, ?_⟩
  -- For `t` small and positive, `q₀ (path n 0 t) = (csqrt (path n 0 t))^n • F₀ (path n 0 t)`
  -- and `‖(csqrt x)^n‖² = ‖x‖^n`, so `first / ‖x‖^n = evaluate ... (F₀ x)`!
  have hpath_lim : Tendsto (fun t : ℝ => Contour.path n 0 t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hcont : Continuous (fun t : ℝ => Contour.path n 0 t) := by
      unfold Contour.path; fun_prop
    have h0 : Contour.path n 0 0 = 0 := by
      rw [path_l0_first (by unfold Contour.join Contour.kSq; split_ifs <;> norm_num)]; simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : (fun t : ℝ => Contour.first n 0 κ c q₀ t / ‖Contour.path n 0 t‖ ^ n) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ =>
        let x := Contour.path n 0 t
        let N := waveN n 0 x
        let m := x * waveV κ c x
        let M := N + m
        let b := 4 * Complex.I * (κ : ℂ) * x * ((n : ℂ) ^ 2 / N)
        Contour.evaluate κ (Contour.weight n 0 t) (100 / (64 * Contour.mSq n 0 t))
          (-3 / 4 * Contour.weight n 0 t) (Contour.off n 0 t (Contour.tau n 0))
          (Contour.diag n 0 t) (m / M) (b / M) (x / M) (csqrt M)⁻¹ (F₀ x)) := by
    have h1 := hpath_lim.eventually hgerm
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [h1, h2] with t ht_germ ht_pos
    have hre : 0 < (Contour.path n 0 t).re := by simp [Contour.path]; exact ht_pos
    have hq_eq := ht_germ hre
    have hne : Contour.path n 0 t ≠ 0 := fun h => by rw [h] at hre; simp at hre
    have hnorm_csqrt : ‖(csqrt (Contour.path n 0 t)) ^ n‖ ^ 2 = ‖Contour.path n 0 t‖ ^ n := by
      rw [norm_pow, ← pow_mul, mul_comm n 2, pow_mul]
      congr 1
      unfold csqrt
      rw [Complex.norm_cpow_real (Contour.path n 0 t) (1 / 2 : ℝ),
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    unfold Contour.first Contour.form
    rw [hq_eq, evaluate_smul, hnorm_csqrt, mul_div_cancel_left₀ _ (pow_ne_zero n (norm_ne_zero_iff.mpr hne))]
  rw [tendsto_congr' hev_eq]
  -- Evaluate the continuous limit as `t → 0⁺` of `evaluate ... (F₀ (path n 0 t))`
  -- Note `waveN n 0 x = n²`, `mSq n 0 t = n²`, `weight n 0 t = weight n 0 0` are CONSTANT in `t`!
  have hN_const : ∀ t : ℝ, waveN n 0 (Contour.path n 0 t) = (n : ℂ) ^ 2 := by
    intro t; simp [waveN]
  have hmSq_const : ∀ t : ℝ, Contour.mSq n 0 t = (n : ℝ) ^ 2 := by
    intro t; simp [Contour.mSq]
  have hwt_const : ∀ t : ℝ, Contour.weight n 0 t = Contour.weight n 0 0 := by
    intro t; simp [Contour.weight, Contour.mSq]
  have hcsqrt_n2 : csqrt ((n : ℂ) ^ 2) = (n : ℂ) := by
    unfold csqrt
    rw [show ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hoff_const : ∀ t : ℝ, Contour.off n 0 t (Contour.tau n 0) =
      13 / 10 * ((n : ℂ)⁻¹ + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / ((n : ℂ) ^ 3)) := by
    intro t
    unfold Contour.off
    dsimp only
    rw [hN_const, hcsqrt_n2, hwt_const, hmSq_const, Real.sqrt_sq hn_pos.le]
    push_cast; ring
  have hdiag_const : ∀ t : ℝ, Contour.diag n 0 t = -3 / 4 * Contour.weight n 0 0 / (n : ℝ) ^ 2 := by
    intro t
    unfold Contour.diag
    rw [hN_const, hwt_const, norm_pow, Complex.norm_natCast]
  -- Limits of `m/M → 0`, `b/M → 0`, `x/M → 0`, `(csqrt M)⁻¹ → n⁻¹`, `F₀ (path n 0 t) → F₀ 0`
  have hM_lim : Tendsto (fun t : ℝ => waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℂ) ^ 2)) := by
    have h1 : Tendsto (fun t : ℝ => Contour.path n 0 t * waveV κ c (Contour.path n 0 t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hV : Continuous (waveV κ c) := by unfold waveV; fun_prop
      simpa using hpath_lim.mul (hV.continuousAt.tendsto.comp hpath_lim)
    simpa [hN_const] using tendsto_const_nhds.add h1
  have hn2_ne : ((n : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hρ_lim : Tendsto (fun t : ℝ =>
      Contour.path n 0 t * waveV κ c (Contour.path n 0 t) /
        (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hV : Continuous (waveV κ c) := by unfold waveV; fun_prop
    have hnum : Tendsto (fun t : ℝ => Contour.path n 0 t * waveV κ c (Contour.path n 0 t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hpath_lim.mul (hV.continuousAt.tendsto.comp hpath_lim)
    simpa [Pi.div_def] using hnum.div hM_lim hn2_ne
  have hR_lim : Tendsto (fun t : ℝ =>
      4 * Complex.I * (κ : ℂ) * Contour.path n 0 t * ((n : ℂ) ^ 2 / waveN n 0 (Contour.path n 0 t)) /
        (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simp_rw [hN_const, div_self hn2_ne, mul_one]
    have hnum : Tendsto (fun t : ℝ => 4 * Complex.I * (κ : ℂ) * Contour.path n 0 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpath_lim
    have hdiv := hnum.div hM_lim hn2_ne
    rw [zero_div] at hdiv
    simpa only [Pi.div_def, hN_const] using hdiv
  have hC_lim : Tendsto (fun t : ℝ =>
      Contour.path n 0 t /
        (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Pi.div_def] using hpath_lim.div hM_lim hn2_ne
  have hμ_lim : Tendsto (fun t : ℝ =>
      (csqrt (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℂ)⁻¹)) := by
    have hslit : ((n : ℂ) ^ 2) ∈ Complex.slitPlane := by
      left
      rw [show ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      positivity
    have hcsqrt_cont : ContinuousAt csqrt ((n : ℂ) ^ 2) :=
      continuousAt_cpow_const hslit
    have h1 : Tendsto (fun t : ℝ => csqrt (waveN n 0 (Contour.path n 0 t) +
        Contour.path n 0 t * waveV κ c (Contour.path n 0 t))) (𝓝[>] (0 : ℝ)) (𝓝 (n : ℂ)) := by
      rw [← hcsqrt_n2]; exact hcsqrt_cont.tendsto.comp hM_lim
    exact h1.inv₀ (Nat.cast_ne_zero.mpr (by omega))
  have hF_lim : Tendsto (fun t : ℝ => F₀ (Contour.path n 0 t)) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ 0)) :=
    hF₀_an.continuousAt.tendsto.comp hpath_lim
  -- Compute `evaluate` at the limit `(0, 0, 0, n⁻¹, F₀ 0)` and verify it equals `L`!
  have heval_at_0 :
      Contour.evaluate κ (Contour.weight n 0 0) (100 / (64 * (n : ℝ) ^ 2))
        (-3 / 4 * Contour.weight n 0 0)
        (13 / 10 * ((n : ℂ)⁻¹ + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / ((n : ℂ) ^ 3)))
        (-3 / 4 * Contour.weight n 0 0 / (n : ℝ) ^ 2)
        0 0 0 (n : ℂ)⁻¹ (F₀ 0) = L := by
    unfold Contour.evaluate
    rw [hF₀_0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero, neg_zero, zero_div]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcancel0 : (n : ℂ) * v₀ 0 * (n : ℂ)⁻¹ = v₀ 0 := by field_simp [hn_ne]
    have hcancel1 : (n : ℂ) * v₀ 1 * (n : ℂ)⁻¹ = v₀ 1 := by field_simp [hn_ne]
    rw [hcancel0, hcancel1]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
    have h2v0 : ‖v₀ 0 + v₀ 0‖ ^ 2 = 4 * ‖v₀ 0‖ ^ 2 := by
      rw [← two_mul, norm_mul, mul_pow, Complex.norm_ofNat]; norm_num
    have h2v1 : ‖v₀ 1 + v₀ 1‖ ^ 2 = 4 * ‖v₀ 1‖ ^ 2 := by
      rw [← two_mul, norm_mul, mul_pow, Complex.norm_ofNat]; norm_num
    have hz_norm : ‖v₀ 2 * (Real.sqrt κ : ℂ)‖ ^ 2 = κ * ‖v₀ 2‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hκ.le]; ring
    have hw_norm : ‖(n : ℂ) * v₀ 2 * (Real.sqrt κ : ℂ)‖ ^ 2 = (n : ℝ) ^ 2 * κ * ‖v₀ 2‖ ^ 2 := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hκ.le]; ring
    have hre_cross :
        (conj (v₀ 2 * (Real.sqrt κ : ℂ)) *
          (13 / 10 * ((n : ℂ)⁻¹ + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / (n : ℂ) ^ 3)) *
          ((n : ℂ) * v₀ 2 * (Real.sqrt κ : ℂ))).re = (13 / 10 : ℝ) * κ * ‖v₀ 2‖ ^ 2 := by
      have hconj_v : conj (v₀ 2) * v₀ 2 = ((‖v₀ 2‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hconj_rt : conj (Real.sqrt κ : ℂ) * (Real.sqrt κ : ℂ) = (κ : ℂ) := by
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hκ.le]
      have hprod : conj (v₀ 2 * (Real.sqrt κ : ℂ)) *
          (13 / 10 * ((n : ℂ)⁻¹ + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / (n : ℂ) ^ 3)) *
          ((n : ℂ) * v₀ 2 * (Real.sqrt κ : ℂ)) =
          ((13 / 10 * κ * ‖v₀ 2‖ ^ 2 : ℝ) : ℂ) *
            (1 + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) / (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
        simp only [map_mul]
        calc conj (v₀ 2) * conj (Real.sqrt κ : ℂ) *
              (13 / 10 * ((n : ℂ)⁻¹ + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / (n : ℂ) ^ 3)) *
              ((n : ℂ) * v₀ 2 * (Real.sqrt κ : ℂ))
            = (13 / 10 : ℂ) * (conj (Real.sqrt κ : ℂ) * (Real.sqrt κ : ℂ)) * (conj (v₀ 2) * v₀ 2) *
              (((n : ℂ)⁻¹ + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / (n : ℂ) ^ 3) * (n : ℂ)) := by ring
          _ = (13 / 10 : ℂ) * (κ : ℂ) * ((‖v₀ 2‖ ^ 2 : ℝ) : ℂ) *
              (1 + Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 0) : ℝ) : ℂ) / (n : ℂ) ^ 2) := by
              rw [hconj_rt, hconj_v]; congr 1; field_simp [hn_ne]
          _ = _ := by push_cast; ring
      rw [hprod, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    rw [h2v0, h2v1, hz_norm, hw_norm, hre_cross]
    dsimp only [L]
    have hn2_r : (n : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hn2_r]
    ring
  rw [← heval_at_0]
  -- Apply `tendsto_evaluate`!
  simp_rw [hmSq_const, hwt_const, hoff_const, hdiag_const]
  exact tendsto_evaluate tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds hρ_lim hR_lim hC_lim hμ_lim hF_lim

/-- Real analyticity of `t ↦ Contour.first n 0 κ c q₀ t` on `(0, Contour.join n 0)`. -/
lemma contour_first_analytic_l0
    {n : ℕ} {κ c : ℝ} {q₀ : ℂ → SixState}
    (hn : 1 ≤ n) (hκ : 0 < κ)
    (hq₀_an : AnalyticOnNhd ℂ q₀ {x : ℂ | 0 < x.re}) :
    AnalyticOnNhd ℝ (Contour.first n 0 κ c q₀) (Set.Ioo 0 (Contour.join n 0)) := by
  intro t ht
  -- On `Ioo 0 (join n 0)`, `path n 0 s = s * (1 + i * eta n 0)` is real-analytic and stays in `{Re > 0}`
  let pathfn : ℝ → ℂ := fun s => (s : ℂ) * (1 + Complex.I * (Contour.eta n 0 : ℂ))
  have hpath_eq : (fun s : ℝ => Contour.path n 0 s) =ᶠ[𝓝 t] pathfn := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact path_l0_first hs.2.le
  have hpath_an : AnalyticAt ℝ pathfn t :=
    (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
  have hpt_re : 0 < (pathfn t).re := by
    dsimp only [pathfn]; simp [ht.1]
  have hpt_im : 0 ≤ (pathfn t).im := by
    have he : 0 ≤ Contour.eta n 0 := by unfold Contour.eta Contour.kSq; split_ifs <;> norm_num
    dsimp only [pathfn]; simp; exact mul_nonneg ht.1.le he
  have hq_an : AnalyticAt ℝ (fun s : ℝ => q₀ (pathfn s)) t :=
    ((hq₀_an _ hpt_re).restrictScalars (𝕜 := ℝ)).comp (g := q₀) hpath_an
  -- `M(x) = n² + x * waveV κ c x` lies in `Complex.slitPlane` at `x = path n 0 t`
  let Mfn : ℝ → ℂ := fun s => (n : ℂ) ^ 2 + pathfn s * waveV κ c (pathfn s)
  have hM_an : AnalyticAt ℝ Mfn t := by
    dsimp only [Mfn, waveV]
    exact analyticAt_const.add (hpath_an.mul (analyticAt_const.mul ((analyticAt_const.sub hpath_an).sub analyticAt_const)))
  have hM_slit : Mfn t ∈ Complex.slitPlane := by
    let x := pathfn t
    have hne_re : 0 < (Mfn t).re * x.re + (Mfn t).im * x.im := by
      have heq : (Mfn t).re * x.re + (Mfn t).im * x.im =
          (n : ℝ) ^ 2 * x.re + κ * x.im * (x.re ^ 2 + x.im ^ 2) := by
        dsimp only [Mfn, x, waveV]
        simp [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
          Complex.one_re, Complex.one_im]
        ring
      rw [heq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hp1 : 0 < (n : ℝ) ^ 2 * x.re := by positivity
      have hp2 : 0 ≤ κ * x.im * (x.re ^ 2 + x.im ^ 2) := by positivity
      linarith
    change 0 < (Mfn t).re ∨ (Mfn t).im ≠ 0
    by_cases him : (Mfn t).im = 0
    · rw [him, zero_mul, add_zero] at hne_re
      exact Or.inl (pos_of_mul_pos_left hne_re hpt_re.le)
    · exact Or.inr him
  have hM_ne : Mfn t ≠ 0 := Complex.slitPlane_ne_zero hM_slit
  have hcsqrt_an : AnalyticAt ℝ (fun s : ℝ => csqrt (Mfn s)) t := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => Complex.exp (Complex.log z * ((1 / 2 : ℝ) : ℂ))) (Mfn t) :=
      ((analyticAt_clog hM_slit).mul analyticAt_const).cexp
    have h2 : AnalyticAt ℂ csqrt (Mfn t) := by
      refine h1.congr ?_
      filter_upwards [Complex.isOpen_slitPlane.eventually_mem hM_slit] with z hz
      exact (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz) _).symm
    exact (h2.restrictScalars (𝕜 := ℝ)).comp (g := csqrt) hM_an
  have hcsqrt_ne : csqrt (Mfn t) ≠ 0 := by
    unfold csqrt
    intro h0
    have hnorm := congrArg norm h0
    rw [Complex.norm_cpow_real _ (1 / 2 : ℝ), norm_zero] at hnorm
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hM_ne) _).ne' hnorm
  -- Express `Contour.first n 0 κ c q₀` locally as a real-analytic combination of `hpath_an`, `hM_an`, `hcsqrt_an`, `hq_an`!
  have hnorm_sq_an : ∀ {f : ℝ → ℂ}, AnalyticAt ℝ f t → AnalyticAt ℝ (fun s : ℝ => ‖f s‖ ^ 2) t := by
    intro f hf
    have heq : (fun s : ℝ => ‖f s‖ ^ 2) = (fun s : ℝ => (f s).re ^ 2 + (f s).im ^ 2) := by
      ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.analyticAt (f t)).comp hf).pow 2 |>.add
      (((Complex.imCLM.analyticAt (f t)).comp hf).pow 2)
  have hconj_an : ∀ {f : ℝ → ℂ}, AnalyticAt ℝ f t → AnalyticAt ℝ (fun s : ℝ => conj (f s)) t := by
    intro f hf
    exact (Complex.conjCLE.toContinuousLinearMap.analyticAt (f t)).comp hf
  have hre_an : ∀ {f : ℝ → ℂ}, AnalyticAt ℝ f t → AnalyticAt ℝ (fun s : ℝ => (f s).re) t := by
    intro f hf
    exact (Complex.reCLM.analyticAt (f t)).comp hf
  let ρfn : ℝ → ℂ := fun s => pathfn s * waveV κ c (pathfn s) / Mfn s
  let Rfn : ℝ → ℂ := fun s => 4 * Complex.I * (κ : ℂ) * pathfn s / Mfn s
  let Cfn : ℝ → ℂ := fun s => pathfn s / Mfn s
  let μfn : ℝ → ℂ := fun s => (csqrt (Mfn s))⁻¹
  have hρ_an : AnalyticAt ℝ ρfn t :=
    (hpath_an.mul (analyticAt_const.mul ((analyticAt_const.sub hpath_an).sub analyticAt_const))).div hM_an hM_ne
  have hR_an : AnalyticAt ℝ Rfn t := (analyticAt_const.mul hpath_an).div hM_an hM_ne
  have hC_an : AnalyticAt ℝ Cfn t := hpath_an.div hM_an hM_ne
  have hμ_an : AnalyticAt ℝ μfn t := hcsqrt_an.inv hcsqrt_ne
  have hu_an : ∀ i : Fin 6, AnalyticAt ℝ (fun s : ℝ => q₀ (pathfn s) i) t :=
    fun i => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i).analyticAt _).comp hq_an
  have hS_an : AnalyticAt ℝ (fun s : ℝ => -Rfn s * (2 - ρfn s)) t :=
    hR_an.neg.mul (analyticAt_const.sub hρ_an)
  have hA_an := (hu_an 0).sub (hR_an.mul (hu_an 2))
  have hB_an := (hu_an 1).sub (hS_an.mul (hu_an 2))
  have hA1_an := (hu_an 3).sub (hR_an.mul (hu_an 5))
  have hB1_an := (hu_an 4).sub (hS_an.mul (hu_an 5))
  have hz_an := ((hu_an 2).sub (hC_an.mul (hB_an.add (hρ_an.mul hA_an)))).mul (analyticAt_const (v := (Real.sqrt κ : ℂ)))
  have hw_an := ((hu_an 5).sub (hC_an.mul (hB1_an.add (hρ_an.mul hA1_an)))).mul (analyticAt_const (v := (Real.sqrt κ : ℂ)))
  have hf0_an := hA_an.add (hA1_an.mul hμ_an)
  have hf2_an := hA_an.sub (hA1_an.mul hμ_an)
  have hf1_an := (hB_an.add (hB1_an.mul hμ_an)).sub ((hρ_an.mul hf2_an).div (analyticAt_const (v := (4 : ℂ))) (by norm_num))
  have hf3_an := (hB_an.sub (hB1_an.mul hμ_an)).sub ((hρ_an.mul hf0_an).div (analyticAt_const (v := (4 : ℂ))) (by norm_num))
  have hmain_an : AnalyticAt ℝ (fun s : ℝ =>
      Contour.evaluate κ (Contour.weight n 0 0) (100 / (64 * (n : ℝ) ^ 2))
        (-3 / 4 * Contour.weight n 0 0) (Contour.off n 0 0 (Contour.tau n 0))
        (Contour.diag n 0 0) (ρfn s) (Rfn s) (Cfn s) (μfn s) (q₀ (pathfn s))) t := by
    unfold Contour.evaluate
    exact (analyticAt_const.mul (((analyticAt_const.mul (hnorm_sq_an hf0_an)).add (hnorm_sq_an hf1_an)).sub
      (analyticAt_const.mul ((analyticAt_const.mul (hnorm_sq_an hf2_an)).add (hnorm_sq_an hf3_an))))).add
      (((analyticAt_const.mul (hnorm_sq_an hz_an)).add
        (analyticAt_const.mul (hre_an (((hconj_an hz_an).mul analyticAt_const).mul hw_an)))).add
        (analyticAt_const.mul (hnorm_sq_an hw_an)))
  refine hmain_an.congr ?_
  filter_upwards [hpath_eq] with s hs
  have hn2_ne : ((n : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  unfold Contour.first Contour.form
  dsimp only [ρfn, Rfn, Cfn, μfn, Mfn, pathfn]
  simp only [hs, waveN, Contour.mSq, Contour.weight, Contour.off, Contour.diag,
    Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul, add_zero, div_self hn2_ne, mul_one]
  rfl

lemma path_re (n : ℕ) (l t : ℝ) : (Contour.path n l t).re = t := by
  simp [Contour.path]

set_option maxHeartbeats 600000 in
/-- Large-`κ` (`κ ≥ 10000`) contradiction via `l → 0⁺` limits of `hstart`, `hderiv`, `hwall`,
    combined with eq. (5.7) and real analyticity on `(0, Contour.join n 0)`. -/
lemma large_kappa_contradiction
    (hCh : ChandlerInputs)
    {n : ℕ} {κ c b1 u1 : ℝ} {q₀ F₀ : ℂ → SixState} {v₀ : Fin 3 → ℂ} {l0 : ℝ}
    {qreg qwall : ℝ → ℂ → SixState}
    (hn : 1 ≤ n) (hκ_ge : 10000 ≤ κ) (hl0 : 0 < l0) (hv₀ : v₀ ≠ 0)
    (hb_ge_j : Real.sqrt (dirichletSq n) ≤ b1) (hj_ge_n : (n : ℝ) ≤ Real.sqrt (dirichletSq n))
    (hu1_nn : 0 ≤ u1)
    (hnb : (n : ℝ) * b1 ^ 2 ≤ κ + u1 * b1)
    (hju : dirichletSq n * u1 < 4 * κ)
    (hc_lo : -2 / (n : ℝ) ^ 2 - u1 * b1 / (n * κ) ≤ c)
    (hc_hi : c ≤ 1 + u1 * b1 / (n * κ))
    (hdist : κ * speedDistance c * u1 ≤ 4 * κ)
    (hq₀_an : AnalyticOnNhd ℂ q₀ {x : ℂ | 0 < x.re})
    (hF₀_an : AnalyticAt ℂ F₀ 0)
    (hF₀_0 : F₀ 0 = ![v₀ 0, v₀ 1, v₀ 2, (n : ℂ) * v₀ 0, (n : ℂ) * v₀ 1, (n : ℂ) * v₀ 2])
    (hgerm : ∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → q₀ x = (csqrt x) ^ n • F₀ x)
    (hreg_sol : ∀ l ∈ Set.Ioo 0 l0,
      (∀ x : ℂ, 0 < x.re → qreg l x ≠ 0 ∧ ∃ v, HasDerivAt (qreg l) v x ∧ SixAt n l κ c x (qreg l x) v) ∧
      qreg l 0 = 0 ∧ ContinuousWithinAt (qreg l) {x : ℂ | 0 < x.re} 0 ∧
      (∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
        ∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → qreg l x = (csqrt x) ^ n • F x))
    (hwall_sol : ∀ l ∈ Set.Ioo 0 l0,
      planeSolution n l κ c (qwall l) ∧
      qwall l 1 0 = 0 ∧ qwall l 1 2 = 0 ∧ qwall l 1 5 = 0 ∧
      (∀ x : ℂ, 0 < x.re → qwall l x ≠ 0))
    (hreg_lim1 : ∀ t ∈ Set.Ioc 0 (Contour.join n 0),
      Tendsto (fun l : ℝ => qreg l (Contour.path n l t)) (𝓝[>] 0) (𝓝 (q₀ (Contour.path n 0 t))))
    (hreg_wall_lim2 : ∀ t ∈ Set.Icc (Contour.join n 0) 1,
      Tendsto (fun l : ℝ => qreg l (Contour.path n l t)) (𝓝[>] 0) (𝓝 (q₀ (Contour.path n 0 t))) ∧
      Tendsto (fun l : ℝ => qwall l (Contour.path n l t)) (𝓝[>] 0) (𝓝 (q₀ (Contour.path n 0 t)))) :
    False := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) hκ_ge
  obtain ⟨_, _, hlarge⟩ :=
    limiting_param_bounds hn hκ_pos hb_ge_j hj_ge_n hu1_nn hnb hju hc_lo hc_hi hdist
  obtain ⟨hn3_lt, hc_abs⟩ := hlarge hκ_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hjoin_bounds : 3 / 8 ≤ Contour.join n 0 ∧ Contour.join n 0 ≤ 1 / 2 := by
    unfold Contour.join Contour.kSq; split_ifs <;> norm_num
  have hjoin_pos : 0 < Contour.join n 0 := lt_of_lt_of_le (by norm_num) hjoin_bounds.1
  -- For `0 < l < l_small`, `join n l = join n 0`, `eta n l = eta n 0`, `tau n l = tau n 0`,
  -- `(3 ≤ kSq n l ↔ 3 ≤ n²)`, `(10000 ≤ kSq n l ↔ 10000 ≤ n²)`, and `(√(kSq n l))³ < (189/100)³ κ`!
  have hbranch_eq : ∀ l : ℝ, 0 < l → l < 1 / 2 →
      (3 ≤ Contour.kSq n l ↔ 3 ≤ (n : ℝ) ^ 2) ∧
      (10000 ≤ Contour.kSq n l ↔ 10000 ≤ (n : ℝ) ^ 2) ∧
      Contour.join n l = Contour.join n 0 ∧
      Contour.eta n l = Contour.eta n 0 ∧
      Contour.tau n l = Contour.tau n 0 := by
    intro l hl0' hl_half
    have hl2 : l ^ 2 < 1 / 4 := by nlinarith
    have h3 : 3 ≤ Contour.kSq n l ↔ 3 ≤ (n : ℝ) ^ 2 := by
      unfold Contour.kSq
      constructor
      · intro h
        by_contra hlt; push Not at hlt
        have hn1 : n ≤ 1 := by
          by_contra h2
          have hn2 : 2 ≤ n := by omega
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          nlinarith
        have : (n : ℝ) ^ 2 ≤ 1 := by
          have : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
          nlinarith
        linarith
      · intro h; linarith [sq_nonneg l]
    have h10000 : 10000 ≤ Contour.kSq n l ↔ 10000 ≤ (n : ℝ) ^ 2 := by
      unfold Contour.kSq
      constructor
      · intro h
        by_contra hlt; push Not at hlt
        have hn99 : n ≤ 99 := by
          by_contra h100
          have hn100 : 100 ≤ n := by omega
          have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          nlinarith
        have : (n : ℝ) ^ 2 ≤ 9801 := by
          have : (n : ℝ) ≤ 99 := by exact_mod_cast hn99
          nlinarith
        linarith
      · intro h; linarith [sq_nonneg l]
    refine ⟨h3, h10000, ?_, ?_, ?_⟩
    · unfold Contour.join; simp only [Contour.kSq, zero_pow two_ne_zero, add_zero]
      exact if_congr h3 rfl rfl
    · unfold Contour.eta; simp only [Contour.kSq, zero_pow two_ne_zero, add_zero]
      exact if_congr h3 rfl rfl
    · unfold Contour.tau; simp only [Contour.kSq, zero_pow two_ne_zero, add_zero]
      exact if_congr h3 rfl rfl
  have hwidth_small : ∀ l : ℝ, 0 < l → l < 1 / 2 →
      (Real.sqrt (Contour.kSq n l)) ^ 3 < (189 / 100 : ℝ) ^ 3 * κ := by
    intro l hl0' hl_half
    -- `(n² + l²)^{3/2} ≤ (n² + 1/4)^{3/2} ≤ ((5/4) n²)^{3/2} = (5/4)^{3/2} n³ < 1.4 * 4 κ = 5.6 κ < 6.75 κ`
    have h1 : Contour.kSq n l ≤ (5 / 4 : ℝ) * (n : ℝ) ^ 2 := by
      unfold Contour.kSq
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; nlinarith
      nlinarith
    have hsq : ((Real.sqrt (Contour.kSq n l)) ^ 3) ^ 2 = (Contour.kSq n l) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by unfold Contour.kSq; positivity)]
    have h2 : (Contour.kSq n l) ^ 3 < ((189 / 100 : ℝ) ^ 3 * κ) ^ 2 := by
      have hc1 : (Contour.kSq n l) ^ 3 ≤ (125 / 64 : ℝ) * ((n : ℝ) ^ 3) ^ 2 := by
        calc (Contour.kSq n l) ^ 3 ≤ ((5 / 4 : ℝ) * (n : ℝ) ^ 2) ^ 3 :=
              pow_le_pow_left₀ (by unfold Contour.kSq; positivity) h1 3
          _ = (125 / 64 : ℝ) * ((n : ℝ) ^ 3) ^ 2 := by ring
      have hc2 : ((n : ℝ) ^ 3) ^ 2 < (4 * κ) ^ 2 := by nlinarith [pow_nonneg hn_pos.le 3]
      have hnum : (125 / 64 : ℝ) * 16 < ((189 / 100 : ℝ) ^ 3) ^ 2 := by norm_num
      have h3 : (125 / 64 : ℝ) * (4 * κ) ^ 2 < ((189 / 100 : ℝ) ^ 3 * κ) ^ 2 := by
        have hsqk : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
        nlinarith only [hnum, hsqk]
      linarith [hc1, hc2, h3]
    have hnn1 : 0 ≤ (Real.sqrt (Contour.kSq n l)) ^ 3 := by positivity
    have hnn2 : 0 ≤ (189 / 100 : ℝ) ^ 3 * κ := by positivity
    nlinarith only [hsq, h2, hnn1, hnn2]
  -- Pointwise convergence of `Contour.first n l κ c (qreg l) t → Contour.first n 0 κ c q₀ t`
  -- and `Contour.second n l κ c (qreg/qwall l) t → Contour.second n 0 κ c q₀ t` as `l → 0⁺`!
  have hfirst_lim : ∀ t ∈ Set.Ioc 0 (Contour.join n 0),
      Tendsto (fun l : ℝ => Contour.first n l κ c (qreg l) t) (𝓝[>] 0)
        (𝓝 (Contour.first n 0 κ c q₀ t)) := by
    intro t ht
    have hpath_l : Tendsto (fun l : ℝ => Contour.path n l t) (𝓝[>] 0) (𝓝 (Contour.path n 0 t)) := by
      have hev : (fun l : ℝ => Contour.path n l t) =ᶠ[𝓝[>] 0] fun _ => Contour.path n 0 t := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
        unfold Contour.path
        rw [(hbranch_eq l hl.1 hl.2).2.2.2.1]
      exact tendsto_const_nhds.congr' hev.symm
    have hM_slit : waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t) ∈
        Complex.slitPlane := by
      let x := Contour.path n 0 t
      have hx_re : 0 < x.re := by simp [x, Contour.path]; exact ht.1
      have hx_im : 0 ≤ x.im := by
        have he : 0 ≤ Contour.eta n 0 := by unfold Contour.eta Contour.kSq; split_ifs <;> norm_num
        simp [x, Contour.path]
        exact ⟨mul_nonneg he ht.1.le, by linarith [ht.2, hjoin_bounds.2]⟩
      have hp : 0 < (waveN n 0 x + x * waveV κ c x).re * x.re + (waveN n 0 x + x * waveV κ c x).im * x.im := by
        have heq : (waveN n 0 x + x * waveV κ c x).re * x.re + (waveN n 0 x + x * waveV κ c x).im * x.im =
            (n : ℝ) ^ 2 * x.re + κ * x.im * (x.re ^ 2 + x.im ^ 2) := by
          simp [waveN, waveV, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
            Complex.one_re, Complex.one_im]
          ring
        rw [heq]
        have hp1 : 0 < (n : ℝ) ^ 2 * x.re := by positivity
        have hp2 : 0 ≤ κ * x.im * (x.re ^ 2 + x.im ^ 2) := by positivity
        linarith
      change 0 < (waveN n 0 x + x * waveV κ c x).re ∨ (waveN n 0 x + x * waveV κ c x).im ≠ 0
      by_cases him : (waveN n 0 x + x * waveV κ c x).im = 0
      · rw [him, zero_mul, add_zero] at hp; exact Or.inl (pos_of_mul_pos_left hp hx_re.le)
      · exact Or.inr him
    have hN_slit : waveN n 0 (Contour.path n 0 t) ∈ Complex.slitPlane := by
      left
      rw [show waveN n 0 (Contour.path n 0 t) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by simp [waveN], Complex.ofReal_re]
      positivity
    have hN_lim : Tendsto (fun l : ℝ => waveN n l (Contour.path n l t)) (𝓝[>] 0) (𝓝 (waveN n 0 (Contour.path n 0 t))) := by
      unfold waveN
      have h1 : Tendsto (fun l : ℝ => (l : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun l : ℝ => (l : ℂ) ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (h1.mul hpath_l)
    have hM_lim : Tendsto (fun l : ℝ =>
        waveN n l (Contour.path n l t) + Contour.path n l t * waveV κ c (Contour.path n l t))
        (𝓝[>] 0) (𝓝 (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t))) := by
      have hV : Continuous (waveV κ c) := by unfold waveV; fun_prop
      exact hN_lim.add (hpath_l.mul (hV.continuousAt.tendsto.comp hpath_l))
    have hmSq_lim : Tendsto (fun l : ℝ => Contour.mSq n l t) (𝓝[>] 0) (𝓝 (Contour.mSq n 0 t)) := by
      unfold Contour.mSq
      have hc : Continuous (fun l : ℝ => (n : ℝ) ^ 2 + l ^ 2 * t) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hwt_lim : Tendsto (fun l : ℝ => Contour.weight n l t) (𝓝[>] 0) (𝓝 (Contour.weight n 0 t)) :=
      (continuous_const.min (continuous_id.div_const 49)).continuousAt.tendsto.comp hmSq_lim
    have hD_lim : Tendsto (fun l : ℝ => 100 / (64 * Contour.mSq n l t)) (𝓝[>] 0) (𝓝 (100 / (64 * Contour.mSq n 0 t))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.mul hmSq_lim) ?_
      simp [Contour.mSq]; positivity
    have htau_lim : Tendsto (fun l : ℝ => Contour.tau n l) (𝓝[>] 0) (𝓝 (Contour.tau n 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
      exact ((hbranch_eq l hl.1 hl.2).2.2.2.2).symm
    have hoff_lim : Tendsto (fun l : ℝ => Contour.off n l t (Contour.tau n l)) (𝓝[>] 0)
        (𝓝 (Contour.off n 0 t (Contour.tau n 0))) := by
      unfold Contour.off
      have hcsN : Tendsto (fun l : ℝ => (csqrt (waveN n l (Contour.path n l t)))⁻¹) (𝓝[>] 0)
          (𝓝 (csqrt (waveN n 0 (Contour.path n 0 t)))⁻¹) := by
        have hne : csqrt (waveN n 0 (Contour.path n 0 t)) ≠ 0 := by
          unfold csqrt
          intro h0
          have hnorm := congrArg norm h0
          rw [Complex.norm_cpow_real _ (1 / 2 : ℝ), norm_zero] at hnorm
          exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hN_slit)) _).ne' hnorm
        exact ((continuousAt_cpow_const hN_slit).tendsto.comp hN_lim).inv₀ hne
      have hnum : Tendsto (fun l : ℝ =>
          Complex.I * ((Contour.tau n l * (1 - Contour.weight n l t) : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 (Complex.I * ((Contour.tau n 0 * (1 - Contour.weight n 0 t) : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (htau_lim.mul (tendsto_const_nhds.sub hwt_lim)))
      have hden : Tendsto (fun l : ℝ => (Real.sqrt (Contour.mSq n l t) : ℂ) * waveN n l (Contour.path n l t))
          (𝓝[>] 0) (𝓝 ((Real.sqrt (Contour.mSq n 0 t) : ℂ) * waveN n 0 (Contour.path n 0 t))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_sqrt.continuousAt.tendsto.comp hmSq_lim)).mul hN_lim
      have hden_ne : (Real.sqrt (Contour.mSq n 0 t) : ℂ) * waveN n 0 (Contour.path n 0 t) ≠ 0 := by
        refine mul_ne_zero ?_ (Complex.slitPlane_ne_zero hN_slit)
        simp [Contour.mSq]; positivity
      exact tendsto_const_nhds.mul (hcsN.add (hnum.div hden hden_ne))
    have hdiag_lim : Tendsto (fun l : ℝ => Contour.diag n l t) (𝓝[>] 0) (𝓝 (Contour.diag n 0 t)) := by
      unfold Contour.diag
      exact (tendsto_const_nhds.mul hwt_lim).div hN_lim.norm
        (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hN_slit))
    have hM_ne : waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t) ≠ 0 :=
      Complex.slitPlane_ne_zero hM_slit
    have hρ_lim := (hpath_l.mul ((by unfold waveV; fun_prop : Continuous (waveV κ c)).continuousAt.tendsto.comp hpath_l)).div hM_lim hM_ne
    have hR_lim : Tendsto (fun l : ℝ =>
        4 * Complex.I * (κ : ℂ) * Contour.path n l t * ((n : ℂ) ^ 2 / waveN n l (Contour.path n l t)) /
          (waveN n l (Contour.path n l t) + Contour.path n l t * waveV κ c (Contour.path n l t)))
        (𝓝[>] 0)
        (𝓝 (4 * Complex.I * (κ : ℂ) * Contour.path n 0 t * ((n : ℂ) ^ 2 / waveN n 0 (Contour.path n 0 t)) /
          (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))) :=
      ((tendsto_const_nhds.mul hpath_l).mul
        (tendsto_const_nhds.div hN_lim (Complex.slitPlane_ne_zero hN_slit))).div hM_lim hM_ne
    have hC_lim := hpath_l.div hM_lim hM_ne
    have hμ_lim : Tendsto (fun l : ℝ =>
        (csqrt (waveN n l (Contour.path n l t) + Contour.path n l t * waveV κ c (Contour.path n l t)))⁻¹)
        (𝓝[>] 0)
        (𝓝 (csqrt (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))⁻¹) := by
      have hne : csqrt (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)) ≠ 0 := by
        unfold csqrt; intro h0
        have hnorm := congrArg norm h0
        rw [Complex.norm_cpow_real _ (1 / 2 : ℝ), norm_zero] at hnorm
        exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hM_ne) _).ne' hnorm
      exact ((continuousAt_cpow_const hM_slit).tendsto.comp hM_lim).inv₀ hne
    exact tendsto_evaluate hwt_lim hD_lim (tendsto_const_nhds.mul hwt_lim)
      hoff_lim hdiag_lim hρ_lim hR_lim hC_lim hμ_lim (hreg_lim1 t ht)
  -- Similarly for `Contour.second` at any `t ∈ [join n 0, 1)` (where `y = 1 - t > 0`):
  have hsecond_lim : ∀ (qf : ℝ → ℂ → SixState) (t : ℝ), t ∈ Set.Ico (Contour.join n 0) 1 →
      Tendsto (fun l : ℝ => qf l (Contour.path n l t)) (𝓝[>] 0) (𝓝 (q₀ (Contour.path n 0 t))) →
      Tendsto (fun l : ℝ => Contour.second n l κ c (qf l) t) (𝓝[>] 0)
        (𝓝 (Contour.second n 0 κ c q₀ t)) := by
    intro qf t ht hqf_lim
    have hy_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have ht_pos : 0 < t := lt_of_lt_of_le hjoin_pos ht.1
    have hpath_l : Tendsto (fun l : ℝ => Contour.path n l t) (𝓝[>] 0) (𝓝 (Contour.path n 0 t)) := by
      have hev : (fun l : ℝ => Contour.path n l t) =ᶠ[𝓝[>] 0] fun _ => Contour.path n 0 t := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
        unfold Contour.path; rw [(hbranch_eq l hl.1 hl.2).2.2.2.1]
      exact tendsto_const_nhds.congr' hev.symm
    have hM_slit : waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t) ∈
        Complex.slitPlane := by
      let x := Contour.path n 0 t
      have hx_re : 0 < x.re := by simp [x, Contour.path]; exact ht_pos
      have hx_im : 0 ≤ x.im := by
        have he : 0 ≤ Contour.eta n 0 := by unfold Contour.eta Contour.kSq; split_ifs <;> norm_num
        simp [x, Contour.path]; exact ⟨mul_nonneg he ht_pos.le, ht.2.le⟩
      have hp : 0 < (waveN n 0 x + x * waveV κ c x).re * x.re + (waveN n 0 x + x * waveV κ c x).im * x.im := by
        have heq : (waveN n 0 x + x * waveV κ c x).re * x.re + (waveN n 0 x + x * waveV κ c x).im * x.im =
            (n : ℝ) ^ 2 * x.re + κ * x.im * (x.re ^ 2 + x.im ^ 2) := by
          simp [waveN, waveV, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
            Complex.one_re, Complex.one_im]
          ring
        rw [heq]
        have hp1 : 0 < (n : ℝ) ^ 2 * x.re := by positivity
        have hp2 : 0 ≤ κ * x.im * (x.re ^ 2 + x.im ^ 2) := by positivity
        linarith
      change 0 < (waveN n 0 x + x * waveV κ c x).re ∨ (waveN n 0 x + x * waveV κ c x).im ≠ 0
      by_cases him : (waveN n 0 x + x * waveV κ c x).im = 0
      · rw [him, zero_mul, add_zero] at hp; exact Or.inl (pos_of_mul_pos_left hp hx_re.le)
      · exact Or.inr him
    have hN_slit : waveN n 0 (Contour.path n 0 t) ∈ Complex.slitPlane := by
      left
      rw [show waveN n 0 (Contour.path n 0 t) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by simp [waveN], Complex.ofReal_re]
      positivity
    have hN_lim : Tendsto (fun l : ℝ => waveN n l (Contour.path n l t)) (𝓝[>] 0) (𝓝 (waveN n 0 (Contour.path n 0 t))) := by
      unfold waveN
      have h1 : Tendsto (fun l : ℝ => (l : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous (fun l : ℝ => (l : ℂ) ^ 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (h1.mul hpath_l)
    have hM_lim : Tendsto (fun l : ℝ =>
        waveN n l (Contour.path n l t) + Contour.path n l t * waveV κ c (Contour.path n l t))
        (𝓝[>] 0) (𝓝 (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t))) :=
      hN_lim.add (hpath_l.mul ((by unfold waveV; fun_prop : Continuous (waveV κ c)).continuousAt.tendsto.comp hpath_l))
    have hmSq_lim : Tendsto (fun l : ℝ => Contour.mSq n l t) (𝓝[>] 0) (𝓝 (Contour.mSq n 0 t)) := by
      unfold Contour.mSq
      simpa using ((by fun_prop : Continuous (fun l : ℝ => (n : ℝ) ^ 2 + l ^ 2 * t)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hkSq_lim : Tendsto (fun l : ℝ => Contour.kSq n l) (𝓝[>] 0) (𝓝 (Contour.kSq n 0)) := by
      unfold Contour.kSq
      simpa using ((by fun_prop : Continuous (fun l : ℝ => (n : ℝ) ^ 2 + l ^ 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hwt_lim : Tendsto (fun l : ℝ => Contour.weight n l t) (𝓝[>] 0) (𝓝 (Contour.weight n 0 t)) :=
      (continuous_const.min (continuous_id.div_const 49)).continuousAt.tendsto.comp hmSq_lim
    have hM_ne := Complex.slitPlane_ne_zero hM_slit
    have hN_ne := Complex.slitPlane_ne_zero hN_slit
    have hρ_lim := (hpath_l.mul ((by unfold waveV; fun_prop : Continuous (waveV κ c)).continuousAt.tendsto.comp hpath_l)).div hM_lim hM_ne
    have hR_lim := (((tendsto_const_nhds (x := 4 * Complex.I * (κ : ℂ))).mul hpath_l).mul
      ((tendsto_const_nhds (x := ((n : ℂ) ^ 2))).div hN_lim hN_ne)).div hM_lim hM_ne
    have hC_lim := hpath_l.div hM_lim hM_ne
    have hμ_lim : Tendsto (fun l : ℝ =>
        (csqrt (waveN n l (Contour.path n l t) + Contour.path n l t * waveV κ c (Contour.path n l t)))⁻¹)
        (𝓝[>] 0)
        (𝓝 (csqrt (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)))⁻¹) := by
      have hne : csqrt (waveN n 0 (Contour.path n 0 t) + Contour.path n 0 t * waveV κ c (Contour.path n 0 t)) ≠ 0 := by
        unfold csqrt; intro h0
        have hnorm := congrArg norm h0
        rw [Complex.norm_cpow_real _ (1 / 2 : ℝ), norm_zero] at hnorm
        exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hM_ne) _).ne' hnorm
      exact ((continuousAt_cpow_const hM_slit).tendsto.comp hM_lim).inv₀ hne
    have hDsq_lim : Tendsto (fun l : ℝ =>
        100 / (Contour.mSq n l t * (((1 - t) + |c|) / ((1 - Contour.join n 0) + |c|)) *
          (2 / 5 + 38 / 5 * (Real.sqrt ((1 - t) / (1 - Contour.join n 0))) ^ 3) ^ 2)) (𝓝[>] 0)
        (𝓝 (100 / (Contour.mSq n 0 t * (((1 - t) + |c|) / ((1 - Contour.join n 0) + |c|)) *
          (2 / 5 + 38 / 5 * (Real.sqrt ((1 - t) / (1 - Contour.join n 0))) ^ 3) ^ 2))) := by
      have hy0_pos : 0 < 1 - Contour.join n 0 := by linarith [hjoin_bounds.2]
      have hden_pos : 0 < Contour.mSq n 0 t * (((1 - t) + |c|) / ((1 - Contour.join n 0) + |c|)) *
          (2 / 5 + 38 / 5 * (Real.sqrt ((1 - t) / (1 - Contour.join n 0))) ^ 3) ^ 2 := by
        have hm0 : 0 < Contour.mSq n 0 t := by simp [Contour.mSq]; positivity
        have hfrac : 0 < ((1 - t) + |c|) / ((1 - Contour.join n 0) + |c|) := by positivity
        have hbr : 0 < 2 / 5 + 38 / 5 * (Real.sqrt ((1 - t) / (1 - Contour.join n 0))) ^ 3 := by positivity
        positivity
      exact tendsto_const_nhds.div ((hmSq_lim.mul tendsto_const_nhds).mul tendsto_const_nhds) hden_pos.ne'
    have hkSq0_ne : Contour.kSq n 0 ≠ 0 := by simp [Contour.kSq]; positivity
    by_cases h3 : 3 ≤ (n : ℝ) ^ 2
    · -- Branch `3 ≤ K` (constant for `l ∈ (0, 1/2)`)
      have hev_sec : (fun l : ℝ => Contour.second n l κ c (qf l) t) =ᶠ[𝓝[>] 0]
          fun l =>
            let y := 1 - t
            let y₀ := 1 - Contour.join n 0
            let v := (Contour.lambda κ c y)⁻¹
            let dv := v - (Contour.lambda κ c y₀)⁻¹
            let K := Contour.kSq n l
            let Dsq := Contour.mSq n l t * ((y + |c|) / (y₀ + |c|)) * (2 / 5 + 38 / 5 * (Real.sqrt (y / y₀)) ^ 3) ^ 2
            Contour.form n l κ c t Dsq
              (-3 / 4 * Contour.weight n l t + 13 / 2 * (1 / y - 2) / K -
                (if 10000 ≤ (n : ℝ) ^ 2 then 4 * (1 - 2 * y) * (1 / 128 - v) else 0))
              (Contour.off n l t (33 / 10 * y))
              (Contour.diag n l t * (7 / 20 + 13 / 10 * y) + 3 / 4 * dv / K) (qf l (Contour.path n l t)) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
        obtain ⟨h3', h10', hj', _, _⟩ := hbranch_eq l hl.1 hl.2
        unfold Contour.second
        rw [hj']
        simp only [h3'.mpr h3, ↓reduceIte]
        congr 2; exact if_congr h10' rfl rfl
      rw [tendsto_congr' hev_sec]
      have hsec0 : Contour.second n 0 κ c q₀ t =
          let y := 1 - t
          let y₀ := 1 - Contour.join n 0
          let v := (Contour.lambda κ c y)⁻¹
          let dv := v - (Contour.lambda κ c y₀)⁻¹
          let K := Contour.kSq n 0
          let Dsq := Contour.mSq n 0 t * ((y + |c|) / (y₀ + |c|)) * (2 / 5 + 38 / 5 * (Real.sqrt (y / y₀)) ^ 3) ^ 2
          Contour.form n 0 κ c t Dsq
            (-3 / 4 * Contour.weight n 0 t + 13 / 2 * (1 / y - 2) / K -
              (if 10000 ≤ (n : ℝ) ^ 2 then 4 * (1 - 2 * y) * (1 / 128 - v) else 0))
            (Contour.off n 0 t (33 / 10 * y))
            (Contour.diag n 0 t * (7 / 20 + 13 / 10 * y) + 3 / 4 * dv / K) (q₀ (Contour.path n 0 t)) := by
        unfold Contour.second
        have h30 : 3 ≤ Contour.kSq n 0 := by simpa [Contour.kSq] using h3
        simp only [h30, ↓reduceIte]
        simp [Contour.kSq]
      rw [hsec0]
      have hp_lim : Tendsto (fun l : ℝ =>
          -3 / 4 * Contour.weight n l t + 13 / 2 * (1 / (1 - t) - 2) / Contour.kSq n l -
            (if 10000 ≤ (n : ℝ) ^ 2 then 4 * (1 - 2 * (1 - t)) * (1 / 128 - (Contour.lambda κ c (1 - t))⁻¹) else 0))
          (𝓝[>] 0)
          (𝓝 (-3 / 4 * Contour.weight n 0 t + 13 / 2 * (1 / (1 - t) - 2) / Contour.kSq n 0 -
            (if 10000 ≤ (n : ℝ) ^ 2 then 4 * (1 - 2 * (1 - t)) * (1 / 128 - (Contour.lambda κ c (1 - t))⁻¹) else 0))) :=
        ((tendsto_const_nhds.mul hwt_lim).add (tendsto_const_nhds.div hkSq_lim hkSq0_ne)).sub tendsto_const_nhds
      have hoff_lim : Tendsto (fun l : ℝ => Contour.off n l t (33 / 10 * (1 - t))) (𝓝[>] 0)
          (𝓝 (Contour.off n 0 t (33 / 10 * (1 - t)))) := by
        unfold Contour.off
        have hcsN : Tendsto (fun l : ℝ => (csqrt (waveN n l (Contour.path n l t)))⁻¹) (𝓝[>] 0)
            (𝓝 (csqrt (waveN n 0 (Contour.path n 0 t)))⁻¹) := by
          have hne : csqrt (waveN n 0 (Contour.path n 0 t)) ≠ 0 := by
            unfold csqrt; intro h0
            have hnorm := congrArg norm h0
            rw [Complex.norm_cpow_real _ (1 / 2 : ℝ), norm_zero] at hnorm
            exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hN_ne) _).ne' hnorm
          exact ((continuousAt_cpow_const hN_slit).tendsto.comp hN_lim).inv₀ hne
        have hnum := (tendsto_const_nhds (x := Complex.I)).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := 33 / 10 * (1 - t))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hwt_lim)))
        have hden := (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_sqrt.continuousAt.tendsto.comp hmSq_lim)).mul hN_lim
        have hden_ne : (Real.sqrt (Contour.mSq n 0 t) : ℂ) * waveN n 0 (Contour.path n 0 t) ≠ 0 := by
          refine mul_ne_zero ?_ hN_ne; simp [Contour.mSq]; positivity
        exact tendsto_const_nhds.mul (hcsN.add (hnum.div hden hden_ne))
      have hdiag_lim : Tendsto (fun l : ℝ => Contour.diag n l t) (𝓝[>] 0) (𝓝 (Contour.diag n 0 t)) := by
        unfold Contour.diag
        exact (tendsto_const_nhds.mul hwt_lim).div hN_lim.norm (norm_ne_zero_iff.mpr hN_ne)
      have he_lim : Tendsto (fun l : ℝ =>
          Contour.diag n l t * (7 / 20 + 13 / 10 * (1 - t)) +
            3 / 4 * ((Contour.lambda κ c (1 - t))⁻¹ - (Contour.lambda κ c (1 - Contour.join n 0))⁻¹) / Contour.kSq n l)
          (𝓝[>] 0)
          (𝓝 (Contour.diag n 0 t * (7 / 20 + 13 / 10 * (1 - t)) +
            3 / 4 * ((Contour.lambda κ c (1 - t))⁻¹ - (Contour.lambda κ c (1 - Contour.join n 0))⁻¹) / Contour.kSq n 0)) :=
        (hdiag_lim.mul tendsto_const_nhds).add (tendsto_const_nhds.div hkSq_lim hkSq0_ne)
      exact tendsto_evaluate hwt_lim hDsq_lim hp_lim hoff_lim he_lim
        hρ_lim hR_lim hC_lim hμ_lim hqf_lim
    · -- Branch `K < 3` (i.e. `n = 1`, constant for `l ∈ (0, 1/2)`)
      have hev_sec : (fun l : ℝ => Contour.second n l κ c (qf l) t) =ᶠ[𝓝[>] 0]
          fun l =>
            let j := Contour.join n 0
            let y := 1 - t
            let y₀ := 1 - j
            let v := (Contour.lambda κ c y)⁻¹
            let dv := v - (Contour.lambda κ c y₀)⁻¹
            let K := Contour.kSq n l
            let Dsq := Contour.mSq n l t * ((y + |c|) / (y₀ + |c|)) * (2 / 5 + 38 / 5 * (Real.sqrt (y / y₀)) ^ 3) ^ 2
            let z := 1 - y / y₀
            let C := fun i => Contour.correction i c y z
            Contour.form n l κ c t Dsq
              ((-3 / 4 * y₀ * Contour.weight n l j + C 0 / K) / y)
              (Contour.off n l j (Contour.tau n 0) + ((C 1 : ℂ) + Complex.I * (C 2 : ℂ)) / (K : ℂ))
              (Contour.diag n l j + (-3 / 200 * z + y / Real.sqrt K * C 3 + 3 / 4 * dv) / K)
              (qf l (Contour.path n l t)) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
        obtain ⟨h3', _, hj', _, htau'⟩ := hbranch_eq l hl.1 hl.2
        unfold Contour.second
        have hnot3 : ¬ 3 ≤ Contour.kSq n l := fun h => h3 (h3'.mp h)
        rw [hj', htau']
        simp only [hnot3, ↓reduceIte]
      rw [tendsto_congr' hev_sec]
      have hsec0 : Contour.second n 0 κ c q₀ t =
          let j := Contour.join n 0
          let y := 1 - t
          let y₀ := 1 - j
          let v := (Contour.lambda κ c y)⁻¹
          let dv := v - (Contour.lambda κ c y₀)⁻¹
          let K := Contour.kSq n 0
          let Dsq := Contour.mSq n 0 t * ((y + |c|) / (y₀ + |c|)) * (2 / 5 + 38 / 5 * (Real.sqrt (y / y₀)) ^ 3) ^ 2
          let z := 1 - y / y₀
          let C := fun i => Contour.correction i c y z
          Contour.form n 0 κ c t Dsq
            ((-3 / 4 * y₀ * Contour.weight n 0 j + C 0 / K) / y)
            (Contour.off n 0 j (Contour.tau n 0) + ((C 1 : ℂ) + Complex.I * (C 2 : ℂ)) / (K : ℂ))
            (Contour.diag n 0 j + (-3 / 200 * z + y / Real.sqrt K * C 3 + 3 / 4 * dv) / K)
            (q₀ (Contour.path n 0 t)) := by
        unfold Contour.second
        have h30 : ¬ 3 ≤ Contour.kSq n 0 := by simpa [Contour.kSq] using h3
        simp only [h30, ↓reduceIte]
      rw [hsec0]
      have hNj_lim : Tendsto (fun l : ℝ => waveN n l (Contour.path n l (Contour.join n 0))) (𝓝[>] 0)
          (𝓝 (waveN n 0 (Contour.path n 0 (Contour.join n 0)))) := by
        have hpath_j : Tendsto (fun l : ℝ => Contour.path n l (Contour.join n 0)) (𝓝[>] 0)
            (𝓝 (Contour.path n 0 (Contour.join n 0))) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
          unfold Contour.path; rw [(hbranch_eq l hl.1 hl.2).2.2.2.1]
        unfold waveN
        have h1 : Tendsto (fun l : ℝ => (l : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous (fun l : ℝ => (l : ℂ) ^ 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.add (h1.mul hpath_j)
      have hmSqj_lim : Tendsto (fun l : ℝ => Contour.mSq n l (Contour.join n 0)) (𝓝[>] 0)
          (𝓝 (Contour.mSq n 0 (Contour.join n 0))) := by
        unfold Contour.mSq
        simpa using ((by fun_prop : Continuous (fun l : ℝ => (n : ℝ) ^ 2 + l ^ 2 * Contour.join n 0)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hwtj_lim : Tendsto (fun l : ℝ => Contour.weight n l (Contour.join n 0)) (𝓝[>] 0)
          (𝓝 (Contour.weight n 0 (Contour.join n 0))) :=
        (continuous_const.min (continuous_id.div_const 49)).continuousAt.tendsto.comp hmSqj_lim
      have hNj_slit : waveN n 0 (Contour.path n 0 (Contour.join n 0)) ∈ Complex.slitPlane := by
        left
        rw [show waveN n 0 (Contour.path n 0 (Contour.join n 0)) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by simp [waveN], Complex.ofReal_re]
        positivity
      have hNj_ne := Complex.slitPlane_ne_zero hNj_slit
      have hp_lim : Tendsto (fun l : ℝ =>
          (-3 / 4 * (1 - Contour.join n 0) * Contour.weight n l (Contour.join n 0) +
            Contour.correction 0 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) / Contour.kSq n l) / (1 - t))
          (𝓝[>] 0)
          (𝓝 ((-3 / 4 * (1 - Contour.join n 0) * Contour.weight n 0 (Contour.join n 0) +
            Contour.correction 0 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) / Contour.kSq n 0) / (1 - t))) :=
        ((tendsto_const_nhds.mul hwtj_lim).add (tendsto_const_nhds.div hkSq_lim hkSq0_ne)).div_const _
      have hoff_lim : Tendsto (fun l : ℝ =>
          Contour.off n l (Contour.join n 0) (Contour.tau n 0) +
            ((Contour.correction 1 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ) +
              Complex.I * (Contour.correction 2 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ)) /
              (Contour.kSq n l : ℂ)) (𝓝[>] 0)
          (𝓝 (Contour.off n 0 (Contour.join n 0) (Contour.tau n 0) +
            ((Contour.correction 1 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ) +
              Complex.I * (Contour.correction 2 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ)) /
              (Contour.kSq n 0 : ℂ))) := by
        have h1 : Tendsto (fun l : ℝ => Contour.off n l (Contour.join n 0) (Contour.tau n 0)) (𝓝[>] 0)
            (𝓝 (Contour.off n 0 (Contour.join n 0) (Contour.tau n 0))) := by
          unfold Contour.off
          have hcsN : Tendsto (fun l : ℝ => (csqrt (waveN n l (Contour.path n l (Contour.join n 0))))⁻¹) (𝓝[>] 0)
              (𝓝 (csqrt (waveN n 0 (Contour.path n 0 (Contour.join n 0))))⁻¹) := by
            have hne : csqrt (waveN n 0 (Contour.path n 0 (Contour.join n 0))) ≠ 0 := by
              unfold csqrt; intro h0
              have hnorm := congrArg norm h0
              rw [Complex.norm_cpow_real _ (1 / 2 : ℝ), norm_zero] at hnorm
              exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hNj_ne) _).ne' hnorm
            exact ((continuousAt_cpow_const hNj_slit).tendsto.comp hNj_lim).inv₀ hne
          have hnum := (tendsto_const_nhds (x := Complex.I)).mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp
              ((tendsto_const_nhds (x := Contour.tau n 0)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hwtj_lim)))
          have hden := (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (Real.continuous_sqrt.continuousAt.tendsto.comp hmSqj_lim)).mul hNj_lim
          have hden_ne : (Real.sqrt (Contour.mSq n 0 (Contour.join n 0)) : ℂ) *
              waveN n 0 (Contour.path n 0 (Contour.join n 0)) ≠ 0 := by
            refine mul_ne_zero ?_ hNj_ne; simp [Contour.mSq]; positivity
          exact tendsto_const_nhds.mul (hcsN.add (hnum.div hden hden_ne))
        have h2 : Tendsto (fun l : ℝ =>
            ((Contour.correction 1 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ) +
              Complex.I * (Contour.correction 2 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ)) /
              (Contour.kSq n l : ℂ)) (𝓝[>] 0)
            (𝓝 (((Contour.correction 1 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ) +
              Complex.I * (Contour.correction 2 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) : ℂ)) /
              (Contour.kSq n 0 : ℂ))) :=
          tendsto_const_nhds.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hkSq_lim)
            (Complex.ofReal_ne_zero.mpr hkSq0_ne)
        exact h1.add h2
      have hdiagj_lim : Tendsto (fun l : ℝ => Contour.diag n l (Contour.join n 0)) (𝓝[>] 0)
          (𝓝 (Contour.diag n 0 (Contour.join n 0))) := by
        unfold Contour.diag
        exact (tendsto_const_nhds.mul hwtj_lim).div hNj_lim.norm (norm_ne_zero_iff.mpr hNj_ne)
      have he_lim : Tendsto (fun l : ℝ =>
          Contour.diag n l (Contour.join n 0) +
            (-3 / 200 * (1 - (1 - t) / (1 - Contour.join n 0)) +
              (1 - t) / Real.sqrt (Contour.kSq n l) * Contour.correction 3 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) +
              3 / 4 * ((Contour.lambda κ c (1 - t))⁻¹ - (Contour.lambda κ c (1 - Contour.join n 0))⁻¹)) /
              Contour.kSq n l) (𝓝[>] 0)
          (𝓝 (Contour.diag n 0 (Contour.join n 0) +
            (-3 / 200 * (1 - (1 - t) / (1 - Contour.join n 0)) +
              (1 - t) / Real.sqrt (Contour.kSq n 0) * Contour.correction 3 c (1 - t) (1 - (1 - t) / (1 - Contour.join n 0)) +
              3 / 4 * ((Contour.lambda κ c (1 - t))⁻¹ - (Contour.lambda κ c (1 - Contour.join n 0))⁻¹)) /
              Contour.kSq n 0)) := by
        have hrtK : Tendsto (fun l : ℝ => Real.sqrt (Contour.kSq n l)) (𝓝[>] 0) (𝓝 (Real.sqrt (Contour.kSq n 0))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hkSq_lim
        have hrtK0_ne : Real.sqrt (Contour.kSq n 0) ≠ 0 :=
          (Real.sqrt_pos.mpr (by simp [Contour.kSq]; positivity)).ne'
        exact hdiagj_lim.add
          (((tendsto_const_nhds.add ((tendsto_const_nhds.div hrtK hrtK0_ne).mul tendsto_const_nhds)).add
            tendsto_const_nhds).div hkSq_lim hkSq0_ne)
      exact tendsto_evaluate hwt_lim hDsq_lim hp_lim hoff_lim he_lim
        hρ_lim hR_lim hC_lim hμ_lim hqf_lim
  -- Step A: Construct entry point `a ∈ [0, join n 0)` and prove `0 ≤ first n 0 κ c q₀ t ≤ first n 0 κ c q₀ (join n 0)`
  -- for all `t ∈ (a, join n 0)`!
  have hactive_first : ∃ a : ℝ, 0 ≤ a ∧ a < Contour.join n 0 ∧
      ∀ t ∈ Set.Ioo a (Contour.join n 0),
        0 ≤ Contour.first n 0 κ c q₀ t ∧
        Contour.first n 0 κ c q₀ t ≤ Contour.first n 0 κ c q₀ (Contour.join n 0) := by
    by_cases hn6 : n ≤ 6
    · -- `1 ≤ n ≤ 6`: take `a = min (28 / √κ) (if c = 1 then 28 / √κ else 784 / (κ * |1 - c|))`
      let a : ℝ := if 28 * Real.sqrt κ ≥ κ * |1 - c| then 28 / Real.sqrt κ else 784 / (κ * |1 - c|)
      have ha_pos : 0 < a := by
        dsimp only [a]; split_ifs with h
        · positivity
        · have : 0 < κ * |1 - c| := by
            have : 0 < 28 * Real.sqrt κ := by positivity
            linarith
          positivity
      have ha_le28 : Real.sqrt κ * a ≤ 28 := by
        dsimp only [a]; split_ifs with h
        · rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hκ_pos).ne']
        · push Not at h
          have hpos : 0 < κ * |1 - c| := lt_trans (by positivity) h
          rw [mul_div_assoc', div_le_iff₀ hpos]
          have : 28 * (28 * Real.sqrt κ) ≤ 28 * (κ * |1 - c|) := by linarith
          linarith
      have ha_le784 : |κ * (1 - c) * a| ≤ 784 := by
        rw [abs_mul, abs_mul, abs_of_pos hκ_pos, abs_of_pos ha_pos]
        dsimp only [a]; split_ifs with h
        · have : κ * |1 - c| * (28 / Real.sqrt κ) ≤ (28 * Real.sqrt κ) * (28 / Real.sqrt κ) :=
            mul_le_mul_of_nonneg_right h (by positivity)
          have h784 : (28 * Real.sqrt κ) * (28 / Real.sqrt κ) = 784 := by
            field_simp [(Real.sqrt_pos.mpr hκ_pos).ne']; norm_num
          linarith
        · push Not at h
          have hpos : 0 < κ * |1 - c| := lt_trans (by positivity) h
          rw [mul_div_cancel₀ _ hpos.ne']
      have ha_hit : Real.sqrt κ * a = 28 ∨ |κ * (1 - c) * a| = 784 := by
        dsimp only [a]; split_ifs with h
        · left; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hκ_pos).ne']
        · right
          push Not at h
          have hpos : 0 < κ * |1 - c| := lt_trans (by positivity) h
          rw [abs_mul, abs_mul, abs_of_pos hκ_pos, abs_of_pos (div_pos (by norm_num) hpos),
              mul_div_cancel₀ _ hpos.ne']
      have ha_lt_join : a < Contour.join n 0 := by
        have h100 : (100 : ℝ) ≤ Real.sqrt κ := by
          rw [show (100 : ℝ) = Real.sqrt 10000 by rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hκ_ge
        have ha_le : a ≤ 28 / 100 := by
          have : 100 * a ≤ Real.sqrt κ * a := by nlinarith
          linarith
        linarith [hjoin_bounds.1]
      refine ⟨a, ha_pos.le, ha_lt_join, ?_⟩
      intro t ht
      -- Pass `hstart` and `hderiv` from `l → 0⁺` to `l = 0`
      have hstart_ev : ∀ᶠ l : ℝ in 𝓝[>] 0,
          0 < Contour.first n l κ c (qreg l) a ∧
          Contour.first n l κ c (qreg l) a ≤ Contour.first n l κ c (qreg l) t ∧
          Contour.first n l κ c (qreg l) t ≤ Contour.first n l κ c (qreg l) (Contour.join n 0) := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hl0 (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
        have hl_l0 : l ∈ Set.Ioo 0 l0 := ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_left _ _)⟩
        have hl_half : l < 1 / 2 := lt_of_lt_of_le hl.2 (min_le_right _ _)
        obtain ⟨h3', _, hj', _, _⟩ := hbranch_eq l hl.1 hl_half
        obtain ⟨hreg_x, hreg0, hregc, hregF⟩ := hreg_sol l hl_l0
        have ha_in : a ∈ Set.Ioo 0 (Contour.join n l) := by rw [hj']; exact ⟨ha_pos, ha_lt_join⟩
        have hl2a_le : l ^ 2 * a ≤ 3 / 4 := by
          have hl2 : l ^ 2 ≤ 1 / 4 := by nlinarith only [hl.1, hl_half]
          have ha1 : a ≤ 1 / 2 := by linarith only [ha_lt_join, hjoin_bounds.2]
          nlinarith only [hl2, ha1, ha_pos, sq_nonneg l]
        have hl2a_49 : l ^ 2 * a ∈ Set.Icc 0 (49 - (n : ℝ) ^ 2) := by
          have hn6r : (n : ℝ) ≤ 6 := Nat.cast_le.mpr hn6
          exact ⟨by positivity, by nlinarith only [hl2a_le, hn6r]⟩
        have hface : (3 ≤ Contour.kSq n l ∧
            (l ^ 2 * a = 49 - (n : ℝ) ^ 2 ∨ Real.sqrt κ * a = 28 ∨ |κ * (1 - c) * a| = 784)) ∨
           (Contour.kSq n l < 3 ∧ n = 1 ∧ l ^ 2 * a ≤ 3 / 4 ∧
            (Real.sqrt κ * a = 28 ∨ |κ * (1 - c) * a| = 784)) := by
          by_cases h3l : 3 ≤ Contour.kSq n l
          · exact Or.inl ⟨h3l, Or.inr ha_hit⟩
          · push Not at h3l
            have hn1 : n = 1 := by
              have h30 : ¬ 3 ≤ (n : ℝ) ^ 2 := fun h => h3l.not_ge (h3'.mpr h)
              by_contra hne
              have hn2 : 2 ≤ n := by omega
              have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              exact h30 (by nlinarith only [hn2r])
            exact Or.inr ⟨h3l, hn1, hl2a_le, ha_hit⟩
        have hst := hCh.hstart n l κ c hl.1 hn hn6 hκ_pos a ha_in hl2a_49
          ⟨by positivity, ha_le28⟩ ha_le784 hface (qreg l) (fun x hx => (hreg_x x hx).2) hregF
          (hreg_x _ (by rw [path_re]; exact ha_pos)).1
        have hact_a : 49 ≤ Contour.mSq n l a ∨ 28 ≤ Real.sqrt κ * a ∨ 784 ≤ |κ * (1 - c) * a| := by
          rcases ha_hit with h | h
          · exact Or.inr (Or.inl h.ge)
          · exact Or.inr (Or.inr h.ge)
        have hact_t : 49 ≤ Contour.mSq n l t ∨ 28 ≤ Real.sqrt κ * t ∨ 784 ≤ |κ * (1 - c) * t| := by
          rcases ha_hit with h | h
          · exact Or.inr (Or.inl (by nlinarith [ht.1, Real.sqrt_pos.mpr hκ_pos]))
          · refine Or.inr (Or.inr ?_)
            rw [abs_mul, abs_mul, abs_of_pos hκ_pos, abs_of_pos (lt_trans ha_pos ht.1)]
            rw [abs_mul, abs_mul, abs_of_pos hκ_pos, abs_of_pos ha_pos] at h
            nlinarith [ht.1, abs_nonneg (1 - c)]
        obtain ⟨hd1, _⟩ := hCh.hderiv n l κ c hl.1 hn hκ_ge (hwidth_small l hl.1 hl_half) hc_abs (qreg l) hreg_x
        have hle1 := (hd1 a t ha_pos.le ht.1.le (by rw [hj']; exact ht.2.le) hact_a (fun h => absurd h ha_pos.ne')).2 ha_pos
        have hle2 := (hd1 t (Contour.join n 0) (lt_trans ha_pos ht.1).le ht.2.le (by rw [hj']) hact_t
          (fun h => absurd h (lt_trans ha_pos ht.1).ne')).2 (lt_trans ha_pos ht.1)
        exact ⟨hst, hle1, hle2⟩
      have h0_le : 0 ≤ Contour.first n 0 κ c q₀ t :=
        ge_of_tendsto (hfirst_lim t ⟨lt_trans ha_pos ht.1, ht.2.le⟩)
          (hstart_ev.mono fun l hl => le_trans hl.1.le hl.2.1)
      have ht_le : Contour.first n 0 κ c q₀ t ≤ Contour.first n 0 κ c q₀ (Contour.join n 0) :=
        le_of_tendsto_of_tendsto (hfirst_lim t ⟨lt_trans ha_pos ht.1, ht.2.le⟩)
          (hfirst_lim (Contour.join n 0) ⟨hjoin_pos, le_rfl⟩)
          (hstart_ev.mono fun l hl => hl.2.2)
      exact ⟨h0_le, ht_le⟩
    · -- `n ≥ 7`: active from `a = 0`!
      push Not at hn6
      have hn7 : 7 ≤ n := by omega
      refine ⟨0, le_rfl, hjoin_pos, ?_⟩
      intro t ht
      have hderiv_ev : ∀ᶠ l : ℝ in 𝓝[>] 0,
          0 ≤ Contour.first n l κ c (qreg l) t ∧
          Contour.first n l κ c (qreg l) t ≤ Contour.first n l κ c (qreg l) (Contour.join n 0) := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hl0 (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
        have hl_l0 : l ∈ Set.Ioo 0 l0 := ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_left _ _)⟩
        have hl_half : l < 1 / 2 := lt_of_lt_of_le hl.2 (min_le_right _ _)
        obtain ⟨_, _, hj', _, _⟩ := hbranch_eq l hl.1 hl_half
        obtain ⟨hreg_x, hreg0, hregc, _⟩ := hreg_sol l hl_l0
        have hm49 : ∀ s : ℝ, 0 ≤ s → 49 ≤ Contour.mSq n l s := by
          intro s hs; unfold Contour.mSq
          have hn7r : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn7
          nlinarith [sq_nonneg l]
        obtain ⟨hd1, _⟩ := hCh.hderiv n l κ c hl.1 hn hκ_ge (hwidth_small l hl.1 hl_half) hc_abs (qreg l) hreg_x
        have h1 := (hd1 0 t le_rfl ht.1.le (by rw [hj']; exact ht.2.le) (Or.inl (hm49 0 le_rfl))
          (fun _ => ⟨hregc, hreg0⟩)).1 rfl
        have h2 := (hd1 t (Contour.join n 0) ht.1.le ht.2.le (by rw [hj']) (Or.inl (hm49 t ht.1.le))
          (fun h => absurd h ht.1.ne')).2 ht.1
        exact ⟨h1, h2⟩
      have h0_le : 0 ≤ Contour.first n 0 κ c q₀ t :=
        ge_of_tendsto (hfirst_lim t ⟨ht.1, ht.2.le⟩) (hderiv_ev.mono fun l hl => hl.1)
      have ht_le : Contour.first n 0 κ c q₀ t ≤ Contour.first n 0 κ c q₀ (Contour.join n 0) :=
        le_of_tendsto_of_tendsto (hfirst_lim t ⟨ht.1, ht.2.le⟩)
          (hfirst_lim (Contour.join n 0) ⟨hjoin_pos, le_rfl⟩)
          (hderiv_ev.mono fun l hl => hl.2)
      exact ⟨h0_le, ht_le⟩
  -- Step B: Find the match `y_e ∈ (0, 1 - join n 0]` and pass second-segment monotonicity + `hwall` to `l = 0`
  let y0 : ℝ := 1 - Contour.join n 0
  have hy0_bounds : 1 / 2 ≤ y0 ∧ y0 ≤ 5 / 8 :=
    ⟨by dsimp only [y0]; linarith [hjoin_bounds.1, hjoin_bounds.2],
     by dsimp only [y0]; linarith [hjoin_bounds.1, hjoin_bounds.2]⟩
  have hy0_pos : 0 < y0 := by linarith [hy0_bounds.1]
  have hlam_cont : Continuous (fun y : ℝ => Contour.lambda κ c y) := by unfold Contour.lambda; fun_prop
  have hlam_mono : StrictMonoOn (fun y : ℝ => Contour.lambda κ c y) (Set.Ici 0) := by
    intro x hx y hy hxy
    unfold Contour.lambda
    rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
    · simp only [zero_mul]
      have hy_pos : 0 < y := hxy
      exact mul_pos hy_pos (Real.sqrt_pos.mpr (mul_pos hκ_pos (by linarith [abs_nonneg c])))
    · have h1 : Real.sqrt (κ * (x + |c|)) < Real.sqrt (κ * (y + |c|)) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hκ_pos])
      exact mul_lt_mul'' hxy h1 hx_pos.le (Real.sqrt_nonneg _)
  have hy_exists : ∃ y_e ∈ Set.Ioc 0 y0, Contour.lambda κ c y_e ≤ 128 ∧
      (y_e = y0 ∨ Contour.lambda κ c y_e = 128) ∧
      (∀ s ∈ Set.Icc 0 y0, Contour.lambda κ c s ≤ 128 → s ≤ y_e) := by
    by_cases htop : Contour.lambda κ c y0 ≤ 128
    · exact ⟨y0, ⟨hy0_pos, le_rfl⟩, htop, Or.inl rfl, fun s hs _ => hs.2⟩
    · push Not at htop
      have h0 : Contour.lambda κ c 0 = 0 := by simp [Contour.lambda]
      have hIVT := intermediate_value_Icc hy0_pos.le hlam_cont.continuousOn
      have h128_mem : (128 : ℝ) ∈ Set.Icc (Contour.lambda κ c 0) (Contour.lambda κ c y0) := by
        rw [h0]; exact ⟨by norm_num, htop.le⟩
      obtain ⟨y_e, hy_mem, hy_eq⟩ := hIVT h128_mem
      have hy_pos : 0 < y_e := by
        rcases hy_mem.1.eq_or_lt with h | h
        · dsimp only at hy_eq; rw [← h, h0] at hy_eq; norm_num at hy_eq
        · exact h
      refine ⟨y_e, ⟨hy_pos, hy_mem.2⟩, hy_eq.le, Or.inr hy_eq, ?_⟩
      intro s hs hslam
      by_contra hgt; push Not at hgt
      have := hlam_mono hy_mem.1 hs.1 hgt
      linarith
  obtain ⟨y_e, hye_mem, hye_le, hye_face, hye_max⟩ := hy_exists
  have hye_gt35 : 35 < Contour.lambda κ c y_e ∧ ((n : ℝ) ^ 2 < 3 → 49 < Contour.lambda κ c y_e) := by
    rcases hye_face with rfl | heq
    · constructor
      · unfold Contour.lambda
        have h1 : (100 : ℝ) * (1 / 2) ^ (3 / 2 : ℝ) ≤ y0 * Real.sqrt (κ * (y0 + |c|)) := by
          have hy_ge : (1 / 2 : ℝ) ≤ y0 := hy0_bounds.1
          have hrt : (100 : ℝ) * Real.sqrt (1 / 2) ≤ Real.sqrt (κ * (y0 + |c|)) := by
            rw [show (100 : ℝ) * Real.sqrt (1 / 2) = Real.sqrt (10000 * (1 / 2)) by
              rw [Real.sqrt_mul (by norm_num), show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg c])
          have hpow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt (1 / 2) := by
            rw [Real.sqrt_eq_rpow]
            conv_rhs => arg 1; rw [← Real.rpow_one (1 / 2 : ℝ)]
            rw [← Real.rpow_add (by norm_num)]; norm_num
          rw [hpow]
          have := mul_le_mul hy_ge hrt (by positivity) hy0_pos.le
          linarith
        have h35 : (35 : ℝ) < 100 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
          have hsq2 : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 1 / 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hsq : (35 : ℝ) ^ 2 < (100 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, hsq2]; norm_num
          have hnn : 0 ≤ 100 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
          nlinarith only [hsq, hnn]
        linarith
      · intro hn3
        have hy0_eq : y0 = 5 / 8 := by
          dsimp only [y0]; unfold Contour.join Contour.kSq
          have hnot : ¬ (3 : ℝ) ≤ (n : ℝ) ^ 2 := hn3.not_ge
          simp [hnot]; norm_num
        rw [hy0_eq]; unfold Contour.lambda
        have hrt : (100 : ℝ) * Real.sqrt (5 / 8) ≤ Real.sqrt (κ * (5 / 8 + |c|)) := by
          rw [show (100 : ℝ) * Real.sqrt (5 / 8) = Real.sqrt (10000 * (5 / 8)) by
            rw [Real.sqrt_mul (by norm_num), show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg c])
        have h49 : (49 : ℝ) < (5 / 8 : ℝ) * (100 * Real.sqrt (5 / 8)) := by
          have hsq : (49 : ℝ) ^ 2 < ((5 / 8 : ℝ) * (100 * Real.sqrt (5 / 8))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have hnn : 0 ≤ (5 / 8 : ℝ) * (100 * Real.sqrt (5 / 8)) := by positivity
          nlinarith only [hsq, hnn]
        nlinarith
    · rw [heq]; exact ⟨by norm_num, fun _ => by norm_num⟩
  have hmatch_ev : ∀ᶠ l : ℝ in 𝓝[>] 0,
      Contour.second n l κ c (qreg l) (Contour.join n 0) ≤ Contour.second n l κ c (qreg l) (1 - y_e) ∧
      Contour.second n l κ c (qwall l) (1 - y_e) < 0 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hl0 (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
    have hl_l0 : l ∈ Set.Ioo 0 l0 := ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_left _ _)⟩
    have hl_half : l < 1 / 2 := lt_of_lt_of_le hl.2 (min_le_right _ _)
    obtain ⟨h3', _, hj', _, _⟩ := hbranch_eq l hl.1 hl_half
    obtain ⟨hreg_x, _, _, _⟩ := hreg_sol l hl_l0
    obtain ⟨hw_plane, hw10, hw12, hw15, hw_ne⟩ := hwall_sol l hl_l0
    have hw_small := hwidth_small l hl.1 hl_half
    have hye_mem_l : y_e ∈ Set.Ioc 0 (1 - Contour.join n l) := by rw [hj']; exact hye_mem
    have hye_face_l : y_e = 1 - Contour.join n l ∨ Contour.lambda κ c y_e = 128 := by rw [hj']; exact hye_face
    have hye_max_l : ∀ s ∈ Set.Icc 0 (1 - Contour.join n l), Contour.lambda κ c s ≤ 128 → s ≤ y_e := by
      rw [hj']; exact hye_max
    have h49_l : Contour.kSq n l < 3 → 49 < Contour.lambda κ c y_e := fun h =>
      hye_gt35.2 (by by_contra hge; push Not at hge; exact h.not_ge (h3'.mpr hge))
    have hky_49 : Real.sqrt (Contour.kSq n l) * y_e < 49 := by
      have hye_pos : 0 < y_e := hye_mem.1
      have hκy3 : κ * y_e ^ 3 ≤ (Contour.lambda κ c y_e) ^ 2 := by
        unfold Contour.lambda
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ κ * (y_e + |c|))]
        have h1 : 0 ≤ y_e ^ 2 * (κ * |c|) := by positivity
        nlinarith only [h1]
      have hcube : (Real.sqrt (Contour.kSq n l) * y_e) ^ 3 < 49 ^ 3 := by
        have h1 : (Real.sqrt (Contour.kSq n l) * y_e) ^ 3 = (Real.sqrt (Contour.kSq n l)) ^ 3 * y_e ^ 3 := mul_pow _ _ 3
        rw [h1]
        have h2 : (Real.sqrt (Contour.kSq n l)) ^ 3 * y_e ^ 3 < (189 / 100 : ℝ) ^ 3 * (κ * y_e ^ 3) := by
          have := mul_lt_mul_of_pos_right hw_small (pow_pos hye_pos 3)
          linarith
        have h3 : (Contour.lambda κ c y_e) ^ 2 ≤ 128 ^ 2 := by
          have hlam_nn : 0 ≤ Contour.lambda κ c y_e := by unfold Contour.lambda; positivity
          nlinarith only [hye_le, hlam_nn]
        nlinarith only [h2, h3, hκy3]
      have hnn : 0 ≤ Real.sqrt (Contour.kSq n l) * y_e := by positivity
      by_contra hge; push Not at hge
      have : 49 ^ 3 ≤ (Real.sqrt (Contour.kSq n l) * y_e) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    obtain ⟨_, hd2⟩ := hCh.hderiv n l κ c hl.1 hn hκ_ge hw_small hc_abs (qreg l) hreg_x
    have h2 := hd2 y_e hye_mem_l hye_le hye_max_l
    rw [hj'] at h2
    have h1my_pos : 0 < 1 - y_e := by linarith [hye_mem.2, hjoin_pos]
    have hwl := hCh.hwall n l κ c hl.1 hn hκ_ge hw_small hc_abs y_e hye_mem_l hye_le hye_face_l
      hye_gt35.1 h49_l hky_49 (qwall l) hw_plane hw10 hw12 hw15
      (hw_ne _ (by rw [path_re]; exact h1my_pos))
    exact ⟨h2, hwl⟩
  -- Pass `hmatch_ev` to `l → 0⁺`
  have h1my_Ico : 1 - y_e ∈ Set.Ico (Contour.join n 0) 1 := ⟨by linarith [hye_mem.2], by linarith [hye_mem.1]⟩
  have hjoin_Ico : Contour.join n 0 ∈ Set.Ico (Contour.join n 0) 1 := ⟨le_rfl, by linarith [hjoin_bounds.2]⟩
  have hsec_mono : Contour.second n 0 κ c q₀ (Contour.join n 0) ≤ Contour.second n 0 κ c q₀ (1 - y_e) :=
    le_of_tendsto_of_tendsto
      (hsecond_lim qreg (Contour.join n 0) hjoin_Ico (hreg_wall_lim2 _ ⟨le_rfl, by linarith [hjoin_bounds.2]⟩).1)
      (hsecond_lim qreg (1 - y_e) h1my_Ico (hreg_wall_lim2 _ ⟨h1my_Ico.1, h1my_Ico.2.le⟩).1)
      (hmatch_ev.mono fun l hl => hl.1)
  have hsec_nonpos : Contour.second n 0 κ c q₀ (1 - y_e) ≤ 0 :=
    le_of_tendsto
      (hsecond_lim qwall (1 - y_e) h1my_Ico (hreg_wall_lim2 _ ⟨h1my_Ico.1, h1my_Ico.2.le⟩).2)
      (hmatch_ev.mono fun l hl => hl.2.le)
  have hfirst_join_nonpos : Contour.first n 0 κ c q₀ (Contour.join n 0) ≤ 0 := by
    rw [← contour_agreement_l0]
    exact le_trans hsec_mono hsec_nonpos
  -- Step C: Combine `hactive_first`, `hfirst_join_nonpos`, real analyticity on `(0, join n 0)`, and eq. (5.7)!
  obtain ⟨a, ha_nn, ha_lt, ha_prop⟩ := hactive_first
  have hvanish_sub : ∀ t ∈ Set.Ioo a (Contour.join n 0), Contour.first n 0 κ c q₀ t = 0 := by
    intro t ht
    exact le_antisymm (le_trans (ha_prop t ht).2 hfirst_join_nonpos) (ha_prop t ht).1
  let tmid : ℝ := (a + Contour.join n 0) / 2
  have htmid_in_a : tmid ∈ Set.Ioo a (Contour.join n 0) := ⟨by dsimp only [tmid]; linarith, by dsimp only [tmid]; linarith⟩
  have htmid_in_0 : tmid ∈ Set.Ioo 0 (Contour.join n 0) := ⟨by linarith [ha_nn, htmid_in_a.1], htmid_in_a.2⟩
  have hev_zero : Contour.first n 0 κ c q₀ =ᶠ[𝓝 tmid] 0 := by
    filter_upwards [Ioo_mem_nhds htmid_in_a.1 htmid_in_a.2] with s hs
    exact hvanish_sub s hs
  have hall_zero : EqOn (Contour.first n 0 κ c q₀) 0 (Set.Ioo 0 (Contour.join n 0)) :=
    (contour_first_analytic_l0 hn hκ_pos hq₀_an).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Ioo htmid_in_0 hev_zero
  -- Contradicts the strictly positive limit (5.7) as `t ↓ 0`!
  obtain ⟨hL_pos, hL_lim⟩ := contour_first_asymptotic_pos hn hκ_pos hv₀ hF₀_an hF₀_0 hgerm
  have hzero_lim : Tendsto (fun t : ℝ => Contour.first n 0 κ c q₀ t / ‖Contour.path n 0 t‖ ^ n)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hjoin_pos] with t ht
    rw [hall_zero ht]; simp
  have hL0 : ((100 / (64 * (n : ℝ) ^ 2)) * (64 * ‖v₀ 0‖ ^ 2 + 4 * ‖v₀ 1‖ ^ 2) +
      κ * (26 / 10 - 15 / 10 * Contour.weight n 0 0) * ‖v₀ 2‖ ^ 2) = 0 :=
    tendsto_nhds_unique hL_lim hzero_lim
  linarith

/-! ## 3b. Direct Proof of Parameter Inequalities (5.5)--(5.6) from the Limiting System (5.2) -/

/-- A smooth function `f : ℝ → ℂ` with `f 0 = 0` satisfies `‖f r‖ ≤ M * r` on `[0, 1]`. -/
private lemma smooth_zero_linear_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖f r‖ ≤ M * r := by
  have hc' : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc'.continuousOn
  let M : ℝ := max M0 0
  refine ⟨M, le_max_right _ _, fun r hr => ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0 : ℝ) r) (f := f) (f' := deriv f) (C := M)
    (fun x _ => (hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => le_trans (hM0 x ⟨hx.1, le_trans hx.2 hr.2⟩) (le_max_left _ _))
    (convex_Icc 0 r) (Set.left_mem_Icc.mpr hr.1) (Set.right_mem_Icc.mpr hr.1)
  rw [hf0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1] at hmv
  exact hmv

/-- Limit of `∫ r in ε..1, g r` as `ε → 0⁺` equals `∫ r in Ioo 0 1, g r` for integrable `g`. -/
private lemma tendsto_intervalIntegral_to_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : MeasureTheory.IntegrableOn g (Set.Ioo (0 : ℝ) 1)) :
    Tendsto (fun ε : ℝ => ∫ r in ε..(1 : ℝ), g r) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r in Set.Ioo (0 : ℝ) 1, g r)) := by
  have hg_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc (0 : ℝ) 1) :=
    (MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc).mp hg
  have heq : (∫ r in Set.Ioo (0 : ℝ) 1, g r) = ∫ r in (0 : ℝ)..1, g r := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  rw [heq]
  have hcont : ContinuousOn (fun ε : ℝ => ∫ r in ε..(1 : ℝ), g r) (Set.Icc (0 : ℝ) 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := (1 : ℝ)) (b := (0 : ℝ))
      (by
        rw [Set.uIcc_of_ge (by norm_num : (0 : ℝ) ≤ 1)]
        exact (MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioc_ae_eq_Icc).mp hg_Ioc)
    rw [Set.uIcc_of_ge (by norm_num : (0 : ℝ) ≤ 1)] at h1
    have hneg : (fun ε : ℝ => ∫ r in ε..(1 : ℝ), g r) = fun ε => -(∫ r in (1 : ℝ)..ε, g r) := by
      ext ε; exact intervalIntegral.integral_symm 1 ε
    rw [hneg]
    exact h1.neg
  have hcw := hcont.continuousWithinAt (Set.left_mem_Icc.mpr (by norm_num))
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] (0 : ℝ) := by
    rw [nhdsWithin_le_iff]
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)) Set.Ioo_subset_Icc_self
  exact hcw.tendsto.mono_left hle

/-- Helper: integrability of `r * besselD n f r * conj (g r)` and Dirichlet energy on `Ioo 0 1`
    for smooth `f, g` vanishing at `0`. -/
private lemma smooth_radial_integrable (n : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    MeasureTheory.IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
    MeasureTheory.IntegrableOn (fun r => ‖f r‖ ^ 2 / r) (Set.Ioo (0 : ℝ) 1) ∧
    MeasureTheory.IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
    MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * besselD n f r * conj (g r)) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨Mf, hMf_nn, hMf⟩ := smooth_zero_linear_bound hf hf0
  obtain ⟨Mg, hMg_nn, hMg⟩ := smooth_zero_linear_bound hg hg0
  have hf_c : Continuous f := hf.continuous
  have hg_c : Continuous g := hg.continuous
  have hf'_c : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hf''_c : Continuous (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
  have h1 : MeasureTheory.IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h2 : MeasureTheory.IntegrableOn (fun r => ‖f r‖ ^ 2 / r) (Set.Ioo (0 : ℝ) 1) := by
    refine (MeasureTheory.integrableOn_const (C := Mf ^ 2) (by simp)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro r hr
      exact ((hf_c.norm.pow 2).continuousAt.div continuousAt_id hr.1.ne').continuousWithinAt
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hr.1.le)]
      have hle := hMf r ⟨hr.1.le, hr.2.le⟩
      have hsq : ‖f r‖ ^ 2 ≤ Mf ^ 2 * r ^ 2 := by nlinarith [norm_nonneg (f r)]
      rw [div_le_iff₀ hr.1]
      nlinarith [hr.1, hr.2]
  have h3 : MeasureTheory.IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    have ha : MeasureTheory.IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hb : MeasureTheory.IntegrableOn (fun r => ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      have heq : (fun r : ℝ => ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) = fun r => (n : ℝ) ^ 2 * (‖f r‖ ^ 2 / r) := by
        ext r; ring
      rw [heq]; exact h2.const_mul _
    exact ha.add hb
  have h4 : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * besselD n f r * conj (g r)) (Set.Ioo (0 : ℝ) 1) := by
    have hbd_f'' : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * deriv (deriv f) r * conj (g r)) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hbd_f' : MeasureTheory.IntegrableOn (fun r : ℝ => deriv f r * conj (g r)) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hbd_f : MeasureTheory.IntegrableOn (fun r : ℝ => ((n : ℂ) ^ 2 / (r : ℂ)) * f r * conj (g r)) (Set.Ioo (0 : ℝ) 1) := by
      refine (MeasureTheory.integrableOn_const (C := (n : ℝ) ^ 2 * Mf * Mg) (by simp)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        intro r hr
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
        exact (((continuousAt_const.div Complex.continuous_ofReal.continuousAt hr0).mul
          hf_c.continuousAt).mul (Complex.continuous_conj.comp hg_c).continuousAt).continuousWithinAt
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
        rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr.1, Complex.norm_conj]
        have hf_r := hMf r ⟨hr.1.le, hr.2.le⟩
        have hg_r := hMg r ⟨hr.1.le, hr.2.le⟩
        have hmul : ‖f r‖ * ‖g r‖ ≤ (Mf * Mg) * (r * r) := by
          have := mul_le_mul hf_r hg_r (norm_nonneg _) (mul_nonneg hMf_nn hr.1.le)
          linarith
        have hdiv : (n : ℝ) ^ 2 / r * ‖f r‖ * ‖g r‖ = (n : ℝ) ^ 2 * (‖f r‖ * ‖g r‖ / r) := by ring
        rw [hdiv]
        have hle1 : ‖f r‖ * ‖g r‖ / r ≤ Mf * Mg := by
          rw [div_le_iff₀ hr.1]
          have : r * r ≤ r := by nlinarith [hr.1, hr.2]
          nlinarith [hmul, mul_nonneg hMf_nn hMg_nn]
        have := mul_le_mul_of_nonneg_left hle1 (sq_nonneg (n : ℝ))
        linarith
    refine ((hbd_f''.add hbd_f').sub hbd_f).congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    simp only [Pi.sub_apply, Pi.add_apply]
    unfold besselD
    field_simp [hr0]
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: `HasDerivAt` for `r ↦ conj (f r)` on `ℝ → ℂ`. -/
private lemma hasDerivAt_conj_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (fun t : ℝ => conj (f t)) (conj (deriv f r)) r :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hf.differentiable (by simp) r).hasDerivAt

/-- Radial IBP identity 1: `∫₀¹ -r (D_n f) conj(f) dr = ∫₀¹ (r |f'|² + n² |f|² / r) dr`. -/
private lemma besselD_ibp_self (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∫ r in Set.Ioo (0 : ℝ) 1, -((r : ℂ) * besselD n f r * conj (f r))) =
      ((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨_, _, hE_int, hD_int⟩ := smooth_radial_integrable n hf hf hf0 hf0
  let g : ℝ → ℂ := fun r => (r : ℂ) * besselD n f r * conj (f r) +
    ((r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 : ℝ) : ℂ)
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
    hD_int.add hE_int.ofReal
  let H : ℝ → ℂ := fun r => (r : ℂ) * deriv f r * conj (f r)
  have hH_deriv : ∀ r : ℝ, 0 < r → HasDerivAt H (g r) r := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hd2 : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r).hasDerivAt
    have hd3 : HasDerivAt (fun t : ℝ => conj (f t)) (conj (deriv f r)) r :=
      hasDerivAt_conj_of_contDiff hf r
    have hprod := (hd1.mul hd2).mul hd3
    convert hprod using 1
    simp only [Pi.mul_apply]
    dsimp only [g, besselD]
    have hmc1 : deriv f r * conj (deriv f r) = ((‖deriv f r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmc2 : f r * conj (f r) = ((‖f r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hmc1 hmc2 ⊢
    rw [← hmc1, ← hmc2]
    field_simp [hr0]; ring
  have hε_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (∫ r in ε..(1 : ℝ), g r) = -H ε := by
    intro ε hε
    have h1 : (∫ r in ε..(1 : ℝ), g r) = H 1 - H ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) ?_
      · rw [Set.uIcc_of_le hε.2.le] at hr
        exact hH_deriv r (lt_of_lt_of_le hε.1 hr.1)
      · rw [intervalIntegrable_iff]
        refine ((MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc).mp hg_int).mono_set ?_
        rw [Set.uIoc_of_le hε.2.le]
        exact fun r hr => ⟨lt_trans hε.1 hr.1, hr.2⟩
    have hH1 : H 1 = 0 := by simp [H, hf1]
    rw [h1, hH1, zero_sub]
  have hH_zero : Tendsto (fun ε : ℝ => -H ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ => -H ε) := by
      have hf'_c : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
      have hf_c : Continuous f := hf.continuous
      dsimp only [H]; fun_prop
    have h0 : -H 0 = 0 := by simp [H]
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_zero : (∫ r in Set.Ioo (0 : ℝ) 1, g r) = 0 :=
    tendsto_nhds_unique (tendsto_intervalIntegral_to_Ioo hg_int)
      (hH_zero.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact (hε_eq ε hε).symm))
  have hsplit : (∫ r in Set.Ioo (0 : ℝ) 1, g r) =
      (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * besselD n f r * conj (f r)) +
      ((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 : ℝ) : ℂ) := by
    have hEc : MeasureTheory.IntegrableOn
        (fun r : ℝ => ((r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) :=
      hE_int.ofReal
    dsimp only [g]
    rw [MeasureTheory.integral_add hD_int hEc]
    congr 1
    exact integral_ofReal
  rw [hsplit] at hg_zero
  rw [MeasureTheory.integral_neg]
  exact eq_of_sub_eq_zero (by linear_combination -hg_zero)

/-- Radial IBP identity 2 (symmetry of `D_n` when `g 1 = g' 1 = 0`). -/
private lemma besselD_ibp_sym (n : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg1' : deriv g 1 = 0) :
    (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * besselD n f r * conj (g r)) =
      ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * f r * conj (besselD n g r) := by
  obtain ⟨_, _, _, hfg_int⟩ := smooth_radial_integrable n hf hg hf0 hg0
  obtain ⟨_, _, _, hgf_int⟩ := smooth_radial_integrable n hg hf hg0 hf0
  have hgf_conj_int : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * f r * conj (besselD n g r)) (Set.Ioo (0 : ℝ) 1) := by
    refine MeasureTheory.IntegrableOn.congr_fun (Complex.conjCLE.toContinuousLinearMap.integrable_comp hgf_int) (fun r _ => ?_) measurableSet_Ioo
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  let d : ℝ → ℂ := fun r => (r : ℂ) * besselD n f r * conj (g r) - (r : ℂ) * f r * conj (besselD n g r)
  have hd_int : MeasureTheory.IntegrableOn d (Set.Ioo (0 : ℝ) 1) := hfg_int.sub hgf_conj_int
  let H : ℝ → ℂ := fun r => (r : ℂ) * (deriv f r * conj (g r) - f r * conj (deriv g r))
  have hH_deriv : ∀ r : ℝ, 0 < r → HasDerivAt H (d r) r := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hd_r : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hd_f : HasDerivAt f (deriv f r) r := (hf.differentiable (by simp) r).hasDerivAt
    have hd_f' : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r).hasDerivAt
    have hd_gc : HasDerivAt (fun t : ℝ => conj (g t)) (conj (deriv g r)) r :=
      hasDerivAt_conj_of_contDiff hg r
    have hd_g'c : HasDerivAt (fun t : ℝ => conj (deriv g t)) (conj (deriv (deriv g) r)) r :=
      hasDerivAt_conj_of_contDiff (contDiff_infty_iff_deriv.mp hg).2 r
    have hprod := hd_r.mul ((hd_f'.mul hd_gc).sub (hd_f.mul hd_g'c))
    convert hprod using 1
    simp only [Pi.mul_apply, Pi.sub_apply]
    dsimp only [d, besselD]
    simp only [map_sub, map_add, map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_natCast]
    field_simp [hr0]; ring
  have hε_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (∫ r in ε..(1 : ℝ), d r) = -H ε := by
    intro ε hε
    have h1 : (∫ r in ε..(1 : ℝ), d r) = H 1 - H ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) ?_
      · rw [Set.uIcc_of_le hε.2.le] at hr; exact hH_deriv r (lt_of_lt_of_le hε.1 hr.1)
      · rw [intervalIntegrable_iff]
        refine ((MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc).mp hd_int).mono_set ?_
        rw [Set.uIoc_of_le hε.2.le]
        exact fun r hr => ⟨lt_trans hε.1 hr.1, hr.2⟩
    have hH1 : H 1 = 0 := by simp [H, hg1, hg1']
    rw [h1, hH1, zero_sub]
  have hH_zero : Tendsto (fun ε : ℝ => -H ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hf_c : Continuous f := hf.continuous
    have hg_c : Continuous g := hg.continuous
    have hf'_c : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
    have hg'_c : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
    have hcont : Continuous (fun ε : ℝ => -H ε) := by dsimp only [H]; fun_prop
    have h0 : -H 0 = 0 := by simp [H]
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd_zero : (∫ r in Set.Ioo (0 : ℝ) 1, d r) = 0 :=
    tendsto_nhds_unique (tendsto_intervalIntegral_to_Ioo hd_int)
      (hH_zero.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact (hε_eq ε hε).symm))
  rw [MeasureTheory.integral_sub hfg_int hgf_conj_int] at hd_zero
  exact sub_eq_zero.mp hd_zero

/-- Radial IBP identity 3 (weighted by `h(r) = 1 - r² - c`) plus `Re (2 ∫ r² W' conj W) = -2 radL2Sq W`. -/
private lemma besselD_ibp_weight (n : ℕ) (c : ℝ) {W : ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW0 : W 0 = 0) (hW1 : W 1 = 0) :
    (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * besselD n W r * conj (W r)) =
      -((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ) +
      2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r) ∧
    (2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)).re = -2 * radL2Sq W := by
  obtain ⟨_, _, hE_int, hD_int⟩ := smooth_radial_integrable n hW hW hW0 hW0
  have hW_c : Continuous W := hW.continuous
  have hW'_c : Continuous (deriv W) := (contDiff_infty_iff_deriv.mp hW).2.continuous
  let wt : ℝ → ℝ := fun r => 1 - r ^ 2 - c
  have hwt_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |wt r| ≤ 2 + |c| := fun r hr => by
    dsimp only [wt]
    have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith [hr.1]
    have h3 : |1 - r ^ 2 - c| ≤ |1 - r ^ 2| + |c| := abs_sub _ _
    rw [abs_of_nonneg h1] at h3; linarith
  have h1_int : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * (wt r : ℂ) * besselD n W r * conj (W r)) (Set.Ioo (0 : ℝ) 1) := by
    refine (hD_int.norm.const_mul (2 + |c|)).mono' ?_ ?_
    · have hwt_c : Continuous (fun r : ℝ => (wt r : ℂ)) :=
        Complex.continuous_ofReal.comp (by dsimp only [wt]; fun_prop)
      refine (hwt_c.aestronglyMeasurable.mul hD_int.aestronglyMeasurable).congr ?_
      filter_upwards with r; simp only [Pi.mul_apply]; ring
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have heq : (r : ℂ) * (wt r : ℂ) * besselD n W r * conj (W r) = (wt r : ℂ) * ((r : ℂ) * besselD n W r * conj (W r)) := by ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hwt_bd r hr) (norm_nonneg _)
  have h2_int : MeasureTheory.IntegrableOn (fun r : ℝ => wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
    refine (hE_int.norm.const_mul (2 + |c|)).mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by dsimp only [wt]; fun_prop)).mul hE_int.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hwt_bd r hr) (abs_nonneg _)
  have h3_int : MeasureTheory.IntegrableOn (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)) (Set.Ioo (0 : ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  constructor
  · let g : ℝ → ℂ := fun r => (r : ℂ) * (wt r : ℂ) * besselD n W r * conj (W r) +
      ((wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ) -
      2 * ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)
    have h3' : MeasureTheory.IntegrableOn (fun r : ℝ => 2 * ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)) (Set.Ioo (0 : ℝ) 1) :=
      MeasureTheory.IntegrableOn.congr_fun (h3_int.const_mul (2 : ℂ)) (fun r _ => by ring) measurableSet_Ioo
    have hg_int : MeasureTheory.IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
      (h1_int.add h2_int.ofReal).sub h3'
    let H : ℝ → ℂ := fun r => (r : ℂ) * (wt r : ℂ) * deriv W r * conj (W r)
    have hH_deriv : ∀ r : ℝ, 0 < r → HasDerivAt H (g r) r := by
      intro r hr
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hd_r : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      have hd_wt : HasDerivAt (fun t : ℝ => (wt t : ℂ)) ((-2 * r : ℝ) : ℂ) r := by
        have h1 : HasDerivAt wt (-2 * r) r := by
          have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
            have h := (hasDerivAt_id r).mul (hasDerivAt_id r)
            convert h using 1
            · ext t; simp [sq]
            · simp only [id_eq]; ring
          dsimp only [wt]
          have := ((hasDerivAt_const r (1 : ℝ)).sub hsq).sub (hasDerivAt_const r c)
          convert this using 1; ring
        exact h1.ofReal_comp
      have hd_W' : HasDerivAt (deriv W) (deriv (deriv W) r) r :=
        ((contDiff_infty_iff_deriv.mp hW).2.differentiable (by simp) r).hasDerivAt
      have hd_Wc : HasDerivAt (fun t : ℝ => conj (W t)) (conj (deriv W r)) r :=
        hasDerivAt_conj_of_contDiff hW r
      have hprod := ((hd_r.mul hd_wt).mul hd_W').mul hd_Wc
      convert hprod using 1
      simp only [Pi.mul_apply]
      dsimp only [g, besselD]
      have hmc1 : deriv W r * conj (deriv W r) = ((‖deriv W r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hmc2 : W r * conj (W r) = ((‖W r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hmc1 hmc2 ⊢
      rw [← hmc1, ← hmc2]
      field_simp [hr0]; ring
    have hε_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (∫ r in ε..(1 : ℝ), g r) = -H ε := by
      intro ε hε
      have h1 : (∫ r in ε..(1 : ℝ), g r) = H 1 - H ε := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) ?_
        · rw [Set.uIcc_of_le hε.2.le] at hr; exact hH_deriv r (lt_of_lt_of_le hε.1 hr.1)
        · rw [intervalIntegrable_iff]
          refine ((MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc).mp hg_int).mono_set ?_
          rw [Set.uIoc_of_le hε.2.le]
          exact fun r hr => ⟨lt_trans hε.1 hr.1, hr.2⟩
      have hH1 : H 1 = 0 := by simp [H, hW1]
      rw [h1, hH1, zero_sub]
    have hH_zero : Tendsto (fun ε : ℝ => -H ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ => -H ε) := by dsimp only [H, wt]; fun_prop
      have h0 : -H 0 = 0 := by simp [H]
      rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hg_zero : (∫ r in Set.Ioo (0 : ℝ) 1, g r) = 0 :=
      tendsto_nhds_unique (tendsto_intervalIntegral_to_Ioo hg_int)
        (hH_zero.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact (hε_eq ε hε).symm))
    have hsplit : (∫ r in Set.Ioo (0 : ℝ) 1, g r) =
        (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (wt r : ℂ) * besselD n W r * conj (W r)) +
        ((∫ r in Set.Ioo (0 : ℝ) 1, wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ) -
        2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r) := by
      have h2c : MeasureTheory.IntegrableOn
          (fun r : ℝ => ((wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) :=
        h2_int.ofReal
      have h12 : MeasureTheory.IntegrableOn
          (fun r : ℝ => (r : ℂ) * (wt r : ℂ) * besselD n W r * conj (W r) +
            ((wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) :=
        h1_int.add h2c
      dsimp only [g]
      rw [MeasureTheory.integral_sub h12 h3', MeasureTheory.integral_add h1_int h2c]
      have hof : (∫ r in Set.Ioo (0 : ℝ) 1, ((wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ)) =
          ((∫ r in Set.Ioo (0 : ℝ) 1, wt r * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hof]
      have hmul : (∫ r in Set.Ioo (0 : ℝ) 1, 2 * ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)) =
          2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
      rw [hmul]
    rw [hsplit] at hg_zero
    exact eq_of_sub_eq_zero (by linear_combination hg_zero)
  · -- Prove `Re (2 ∫ r² W' conj W) = -2 radL2Sq W` via FTC on `r² ‖W r‖²`!
    let K : ℝ → ℝ := fun r => r ^ 2 * ‖W r‖ ^ 2
    have hK_deriv : ∀ r : ℝ, HasDerivAt K (2 * r * ‖W r‖ ^ 2 + 2 * r ^ 2 * (deriv W r * conj (W r)).re) r := by
      intro r
      have hW_d : HasDerivAt W (deriv W r) r := (hW.differentiable (by simp) r).hasDerivAt
      have hWc_d : HasDerivAt (fun t : ℝ => conj (W t)) (conj (deriv W r)) r := hasDerivAt_conj_of_contDiff hW r
      have hnorm_d : HasDerivAt (fun t : ℝ => ‖W t‖ ^ 2) (2 * (deriv W r * conj (W r)).re) r := by
        have h1 : HasDerivAt (fun t : ℝ => (W t * conj (W t)).re)
            ((deriv W r * conj (W r) + W r * conj (deriv W r)).re) r :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hW_d.mul hWc_d)
        have heq_fn : (fun t : ℝ => (W t * conj (W t)).re) = fun t : ℝ => ‖W t‖ ^ 2 := by
          ext t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have heq_val : (deriv W r * conj (W r) + W r * conj (deriv W r)).re =
            2 * (deriv W r * conj (W r)).re := by
          have hc : conj (deriv W r * conj (W r)) = W r * conj (deriv W r) := by
            simp [mul_comm]
          rw [← hc, Complex.add_re, Complex.conj_re]; ring
        rwa [heq_fn, heq_val] at h1
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        have h := (hasDerivAt_id r).mul (hasDerivAt_id r)
        convert h using 1
        · ext t; simp [sq]
        · simp only [id_eq]; ring
      have hprod := hsq.mul hnorm_d
      convert hprod using 1; ring
    have hint_K : IntervalIntegrable (fun r => 2 * r * ‖W r‖ ^ 2 + 2 * r ^ 2 * (deriv W r * conj (W r)).re) MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc (by norm_num)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hK_deriv r) hint_K
    have hK01 : K 1 - K 0 = 0 := by simp [K, hW0, hW1]
    rw [hK01, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hFTC
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc] at hFTC
    have hint_a : MeasureTheory.IntegrableOn (fun r => 2 * r * ‖W r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_b : MeasureTheory.IntegrableOn (fun r => 2 * r ^ 2 * (deriv W r * conj (W r)).re) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [MeasureTheory.integral_add hint_a hint_b] at hFTC
    have ha_eq : (∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * ‖W r‖ ^ 2) = 2 * radL2Sq W := by
      unfold radL2Sq
      simpa only [mul_assoc] using MeasureTheory.integral_const_mul (2 : ℝ) (fun r => r * ‖W r‖ ^ 2)
    have hb_eq : (∫ r in Set.Ioo (0 : ℝ) 1, 2 * r ^ 2 * (deriv W r * conj (W r)).re) =
        (2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)).re := by
      have hre : (2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)).re =
          2 * (∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)).re := by simp
      rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h3_int]
      have hpt : ∀ r : ℝ, Complex.reCLM (((r ^ 2 : ℝ) : ℂ) * deriv W r * conj (W r)) =
          r ^ 2 * (deriv W r * conj (W r)).re := fun r => by
        rw [mul_assoc, Complex.reCLM_apply, Complex.re_ofReal_mul]
      simp_rw [hpt]
      simpa only [mul_assoc] using MeasureTheory.integral_const_mul (2 : ℝ)
        (fun r => r ^ 2 * (deriv W r * conj (W r)).re)
    linarith

/-- Radial Cauchy--Schwarz on `(0, 1)` with weight `r dr` for continuous functions. -/
private lemma rad_cauchy_schwarz {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * f r * conj (g r)‖ ≤ radL2 f * radL2 g := by
  have hint_f : MeasureTheory.IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_g : MeasureTheory.IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_fg : MeasureTheory.IntegrableOn (fun r : ℝ => ‖(r : ℂ) * f r * conj (g r)‖) (Set.Ioo (0 : ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h1 : ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * f r * conj (g r)‖ ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, ‖(r : ℂ) * f r * conj (g r)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hparam : ∀ t : ℝ, 0 < t →
      (∫ r in Set.Ioo (0 : ℝ) 1, ‖(r : ℂ) * f r * conj (g r)‖) ≤
        (1 / 2 : ℝ) * t * radL2Sq f + (1 / 2 : ℝ) * t⁻¹ * radL2Sq g := by
    intro t ht
    have hmono : (∫ r in Set.Ioo (0 : ℝ) 1, ‖(r : ℂ) * f r * conj (g r)‖) ≤
        ∫ r in Set.Ioo (0 : ℝ) 1, ((1 / 2 : ℝ) * t * (r * ‖f r‖ ^ 2) + (1 / 2 : ℝ) * t⁻¹ * (r * ‖g r‖ ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_on hint_fg ((hint_f.const_mul _).add (hint_g.const_mul _))
        measurableSet_Ioo fun r hr => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, Complex.norm_conj]
      have ham : ‖f r‖ * ‖g r‖ ≤ (1 / 2 : ℝ) * t * ‖f r‖ ^ 2 + (1 / 2 : ℝ) * t⁻¹ * ‖g r‖ ^ 2 := by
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
      have := mul_le_mul_of_nonneg_left ham hr.1.le
      linarith
    rw [MeasureTheory.integral_add (hint_f.const_mul _) (hint_g.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hnn_f : 0 ≤ radL2Sq f := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
  have hnn_g : 0 ≤ radL2Sq g := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
  refine le_trans h1 ?_
  by_cases hf0 : radL2 f = 0
  · have hfsq : radL2Sq f = 0 := by
      have := Real.sq_sqrt hnn_f; rw [show Real.sqrt (radL2Sq f) = radL2 f from rfl, hf0] at this; linarith
    rw [hf0, zero_mul]
    by_contra hpos; push Not at hpos
    set I := ∫ r in Set.Ioo (0 : ℝ) 1, ‖(r : ℂ) * f r * conj (g r)‖
    have h2 := hparam (max 1 (radL2Sq g / I + 1)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    rw [hfsq, mul_zero, zero_add] at h2
    have ht_pos : 0 < max 1 (radL2Sq g / I + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hgt : radL2Sq g / I < max 1 (radL2Sq g / I + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlt : (max 1 (radL2Sq g / I + 1))⁻¹ * radL2Sq g < I := by
      rw [inv_mul_eq_div, div_lt_iff₀ ht_pos]
      have := (div_lt_iff₀ hpos).mp hgt; linarith
    linarith
  · by_cases hg0 : radL2 g = 0
    · have hgsq : radL2Sq g = 0 := by
        have := Real.sq_sqrt hnn_g; rw [show Real.sqrt (radL2Sq g) = radL2 g from rfl, hg0] at this; linarith
      rw [hg0, mul_zero]
      by_contra hpos; push Not at hpos
      set I := ∫ r in Set.Ioo (0 : ℝ) 1, ‖(r : ℂ) * f r * conj (g r)‖
      have hfpos : 0 < radL2Sq f := lt_of_le_of_ne hnn_f (fun h0 => hf0 (by simp [radL2, ← h0]))
      have h2 := hparam (I / radL2Sq f) (div_pos hpos hfpos)
      rw [hgsq, mul_zero, add_zero] at h2
      have : (1 / 2 : ℝ) * (I / radL2Sq f) * radL2Sq f = (1 / 2 : ℝ) * I := by field_simp [hfpos.ne']
      linarith
    · have hf_pos : 0 < radL2 f := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hf0)
      have hg_pos : 0 < radL2 g := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hg0)
      have h2 := hparam (radL2 g / radL2 f) (div_pos hg_pos hf_pos)
      rw [show radL2Sq f = (radL2 f) ^ 2 from (Real.sq_sqrt hnn_f).symm,
          show radL2Sq g = (radL2 g) ^ 2 from (Real.sq_sqrt hnn_g).symm] at h2
      have heq : (1 / 2 : ℝ) * (radL2 g / radL2 f) * (radL2 f) ^ 2 +
          (1 / 2 : ℝ) * (radL2 g / radL2 f)⁻¹ * (radL2 g) ^ 2 = radL2 f * radL2 g := by
        field_simp [hf_pos.ne', hg_pos.ne']; ring
      linarith

/-- Variational `dirichletSq` lower bound for any smooth `f` with `f 0 = f 1 = 0`. -/
private lemma dirichletSq_mul_radL2Sq_le (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    dirichletSq n * radL2Sq f ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 := by
  obtain ⟨hint1, _, hint2, _⟩ := smooth_radial_integrable n hf hf hf0 hf0
  have hnn1 : 0 ≤ radL2Sq f := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
  have hnn2 : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr =>
      add_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (mul_nonneg (div_nonneg (sq_nonneg _) hr.1.le) (sq_nonneg _))
  rcases hnn1.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hnn2
  · have hbdd : BddBelow {j : ℝ | ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ f 1 = 0 ∧ (1 ≤ n → f 0 = 0) ∧
        MeasureTheory.IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
        MeasureTheory.IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
        (0 < ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2) ∧
        j = (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) /
            (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2)} := by
      refine ⟨0, ?_⟩
      rintro j ⟨g, _, _, _, _, _, hgpos, rfl⟩
      exact div_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr =>
        add_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (mul_nonneg (div_nonneg (sq_nonneg _) hr.1.le) (sq_nonneg _))) hgpos.le
    have hmem : ((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) /
        radL2Sq f) ∈ {j : ℝ | ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ f 1 = 0 ∧ (1 ≤ n → f 0 = 0) ∧
        MeasureTheory.IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
        MeasureTheory.IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
        (0 < ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2) ∧
        j = (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) /
            (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2)} :=
      ⟨f, hf, hf1, fun _ => hf0, hint1, hint2, hpos, rfl⟩
    have hcs := csInf_le hbdd hmem
    exact (le_div_iff₀ hpos).mp hcs

set_option maxHeartbeats 800000 in
/-- **Main Section 5 parameter inequalities (5.5)--(5.6)** proved directly from the limiting
    radial system (5.2) via integration by parts and Cauchy--Schwarz on `(0, 1)`. -/
theorem limiting_radial_parameter_bounds
    {n : ℕ} {κ c : ℝ} {W Ω₁ Y : ℝ → ℂ}
    (hn : 1 ≤ n) (hκ : 0 < κ) (hSys : LimitingRadialSystem n κ c W Ω₁ Y) :
    ∃ b1 u1 : ℝ,
      Real.sqrt (dirichletSq n) ≤ b1 ∧ (n : ℝ) ≤ Real.sqrt (dirichletSq n) ∧
      0 ≤ u1 ∧ (n : ℝ) * b1 ^ 2 ≤ κ + u1 * b1 ∧
      dirichletSq n * u1 < 4 * κ ∧
      -2 / (n : ℝ) ^ 2 - u1 * b1 / (n * κ) ≤ c ∧
      c ≤ 1 + u1 * b1 / (n * κ) ∧
      κ * speedDistance c * u1 ≤ 4 * κ := by
  obtain ⟨hW_sm, hOm_sm, hY_sm, hW0, hW1, hW1', hOm0, hY0, hY1, ⟨r0, hr0, hWr0⟩, hEqs⟩ := hSys
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hj_ge_n : (n : ℝ) ≤ Real.sqrt (dirichletSq n) := le_sqrt_dirichletSq n
  have hj_sq_ge : (n : ℝ) ^ 2 ≤ dirichletSq n := dirichletSq_ge_sq n
  have hj_pos : 0 < dirichletSq n := lt_of_lt_of_le hn_sq_pos hj_sq_ge
  obtain ⟨hW_L2_int, hW_invr_int, hW_E_int, _⟩ := smooth_radial_integrable n hW_sm hW_sm hW0 hW0
  -- Normalization constant `EW = ∫₀¹ (r |W'|² + n² |W|² / r) dr > 0`
  let EW : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2
  have hEW_pos : 0 < EW := by
    have hpos_r : 0 < ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖W r‖ ^ 2 := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
      · have hopen : IsOpen ({r : ℝ | r * ‖W r‖ ^ 2 ≠ 0} ∩ Set.Ioo (0 : ℝ) 1) :=
          (isOpen_ne_fun (by have := hW_sm.continuous; fun_prop) continuous_const).inter isOpen_Ioo
        have hmem : r0 ∈ {r : ℝ | r * ‖W r‖ ^ 2 ≠ 0} ∩ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨?_, hr0⟩
          have h1 : 0 < r0 := hr0.1
          have h2 : 0 < ‖W r0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hWr0)
          exact (mul_pos h1 h2).ne'
        exact hopen.measure_pos MeasureTheory.volume ⟨r0, hmem⟩
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
        exact mul_nonneg hr.1.le (sq_nonneg _)
      · exact hW_L2_int
    have h1 := dirichletSq_mul_radL2Sq_le n hW_sm hW0 hW1
    exact lt_of_lt_of_le (mul_pos hj_pos hpos_r) h1
  -- Normalize `s = n / √EW > 0` so `∫ (r |W̃'|² / n² + |W̃|² / r) = 1` (i.e., `E(W̃) = n²`)!
  let s : ℝ := (n : ℝ) / Real.sqrt EW
  have hs_pos : 0 < s := div_pos hn_pos (Real.sqrt_pos.mpr hEW_pos)
  let Wn : ℝ → ℂ := fun r => (s : ℂ) * W r
  let Omn : ℝ → ℂ := fun r => (s : ℂ) * Ω₁ r
  let Yn : ℝ → ℂ := fun r => (s : ℂ) * Y r
  have hWn_sm : ContDiff ℝ ∞ Wn := contDiff_const.mul hW_sm
  have hOmn_sm : ContDiff ℝ ∞ Omn := contDiff_const.mul hOm_sm
  have hYn_sm : ContDiff ℝ ∞ Yn := contDiff_const.mul hY_sm
  have hWn0 : Wn 0 = 0 := by simp [Wn, hW0]
  have hWn1 : Wn 1 = 0 := by simp [Wn, hW1]
  have hWn1' : deriv Wn 1 = 0 := by
    change deriv (fun r => (s : ℂ) * W r) 1 = 0
    rw [deriv_const_mul _ (hW_sm.differentiable (by simp) 1), hW1', mul_zero]
  have hOmn0 : Omn 0 = 0 := by simp [Omn, hOm0]
  have hYn0 : Yn 0 = 0 := by simp [Yn, hY0]
  have hYn1 : Yn 1 = 0 := by simp [Yn, hY1]
  have hderiv_s : ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ r, deriv (fun t => (s : ℂ) * f t) r = (s : ℂ) * deriv f r :=
    fun f hf r => deriv_const_mul _ (hf.differentiable (by simp) r)
  have hbessel_s : ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ r, besselD n (fun t => (s : ℂ) * f t) r = (s : ℂ) * besselD n f r := by
    intro f hf r
    unfold besselD
    have h1 : deriv (fun t => (s : ℂ) * f t) = fun t => (s : ℂ) * deriv f t := funext (hderiv_s f hf)
    rw [h1, hderiv_s (deriv f) (contDiff_infty_iff_deriv.mp hf).2 r]
    ring
  have hEqs_n : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Omn r = besselD n Wn r ∧
      Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Omn r =
        besselD n (fun t => Omn t + Yn t) r - 4 * Complex.I * (κ : ℂ) * Wn r ∧
      Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Yn r =
        besselD n Yn r + 4 * Complex.I * (κ : ℂ) * Wn r := by
    intro r hr
    obtain ⟨he1, he2, he3⟩ := hEqs r hr
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Omn, Wn]; rw [hbessel_s W hW_sm r, he1]
    · have hsum_eq : (fun t => Omn t + Yn t) = fun t => (s : ℂ) * (Ω₁ t + Y t) := by ext t; dsimp only [Omn, Yn]; ring
      rw [hsum_eq, hbessel_s (fun t => Ω₁ t + Y t) (hOm_sm.add hY_sm) r]
      dsimp only [Omn, Wn]
      calc Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * ((s : ℂ) * Ω₁ r)
          = (s : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Ω₁ r) := by ring
        _ = (s : ℂ) * (besselD n (fun t => Ω₁ t + Y t) r - 4 * Complex.I * (κ : ℂ) * W r) := by rw [he2]
        _ = (s : ℂ) * besselD n (fun t => Ω₁ t + Y t) r - 4 * Complex.I * (κ : ℂ) * ((s : ℂ) * W r) := by ring
    · dsimp only [Yn, Wn]; rw [hbessel_s Y hY_sm r]
      calc Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * ((s : ℂ) * Y r)
          = (s : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Y r) := by ring
        _ = (s : ℂ) * (besselD n Y r + 4 * Complex.I * (κ : ℂ) * W r) := by rw [he3]
        _ = (s : ℂ) * besselD n Y r + 4 * Complex.I * (κ : ℂ) * ((s : ℂ) * W r) := by ring
  -- Normalization value: `∫ (r |Wn'|² + n² |Wn|² / r) = n²`
  have hEWn : (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) = (n : ℝ) ^ 2 := by
    have hpt : ∀ r : ℝ, r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2 =
        s ^ 2 * (r * ‖deriv W r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖W r‖ ^ 2) := fun r => by
      dsimp only [Wn]
      rw [hderiv_s W hW_sm r, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    change s ^ 2 * EW = (n : ℝ) ^ 2
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt hEW_pos.le]
    field_simp [hEW_pos.ne']
  -- Define `b1 = radL2 Omn / n` and `u1 = radL2 Yn`
  let b1 : ℝ := radL2 Omn / (n : ℝ)
  let u1 : ℝ := radL2 Yn
  have hu1_nn : 0 ≤ u1 := Real.sqrt_nonneg _
  have hb1_nn : 0 ≤ b1 := div_nonneg (Real.sqrt_nonneg _) hn_pos.le
  -- Bound 1: `radL2 Wn < 1` and `√(dirichletSq n) * radL2 Wn ≤ n` and `√(dirichletSq n) ≤ b1`
  obtain ⟨hWn_L2_int, hWn_invr_int, hWn_E_int, _⟩ := smooth_radial_integrable n hWn_sm hWn_sm hWn0 hWn0
  have hWn_sq_lt1 : radL2Sq Wn < 1 := by
    -- `∫ r |Wn|² < ∫ |Wn|² / r ≤ 1` since `r < 1 / r` on `(0, 1)` and `Wn r0 ≠ 0`!
    have hlt_invr : radL2Sq Wn < ∫ r in Set.Ioo (0 : ℝ) 1, ‖Wn r‖ ^ 2 / r := by
      have hdiff_pos : 0 < ∫ r in Set.Ioo (0 : ℝ) 1, (‖Wn r‖ ^ 2 / r - r * ‖Wn r‖ ^ 2) := by
        rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsub : Function.support (fun r : ℝ => ‖Wn r‖ ^ 2 / r - r * ‖Wn r‖ ^ 2) ∩ Set.Ioo (0 : ℝ) 1 =
              {r : ℝ | Wn r ≠ 0} ∩ Set.Ioo (0 : ℝ) 1 := by
            ext r; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_ofPred_eq, ne_eq]
            constructor
            · rintro ⟨h, hr⟩; refine ⟨fun h0 => h (by simp [h0]), hr⟩
            · rintro ⟨h, hr⟩
              refine ⟨?_, hr⟩
              have h1 : 0 < ‖Wn r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h)
              have h2 : r < 1 / r := by rw [lt_div_iff₀ hr.1]; nlinarith [hr.1, hr.2]
              have h3 : r * ‖Wn r‖ ^ 2 < ‖Wn r‖ ^ 2 / r := by
                rw [div_eq_mul_inv, mul_comm r]
                exact mul_lt_mul_of_pos_left (by simpa [one_div] using h2) h1
              linarith
          rw [hsub]
          have hopen : IsOpen ({r : ℝ | Wn r ≠ 0} ∩ Set.Ioo (0 : ℝ) 1) :=
            (isOpen_ne_fun hWn_sm.continuous continuous_const).inter isOpen_Ioo
          have hmem : r0 ∈ {r : ℝ | Wn r ≠ 0} ∩ Set.Ioo (0 : ℝ) 1 :=
            ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') hWr0, hr0⟩
          exact hopen.measure_pos MeasureTheory.volume ⟨r0, hmem⟩
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
          have h1 : r ≤ 1 / r := by rw [le_div_iff₀ hr.1]; nlinarith [hr.1, hr.2]
          have h2 : r * ‖Wn r‖ ^ 2 ≤ ‖Wn r‖ ^ 2 / r := by
            rw [div_eq_mul_inv, mul_comm r]
            exact mul_le_mul_of_nonneg_left (by simpa [one_div] using h1) (sq_nonneg _)
          exact sub_nonneg.mpr h2
        · exact hWn_invr_int.sub hWn_L2_int
      rw [MeasureTheory.integral_sub hWn_invr_int hWn_L2_int] at hdiff_pos
      unfold radL2Sq; linarith
    have hinvr_le1 : (∫ r in Set.Ioo (0 : ℝ) 1, ‖Wn r‖ ^ 2 / r) ≤ 1 := by
      have hmono : (n : ℝ) ^ 2 * (∫ r in Set.Ioo (0 : ℝ) 1, ‖Wn r‖ ^ 2 / r) ≤ (n : ℝ) ^ 2 := by
        conv_rhs => rw [← hEWn]
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on (hWn_invr_int.const_mul _) hWn_E_int measurableSet_Ioo fun r hr => ?_
        have : (n : ℝ) ^ 2 * (‖Wn r‖ ^ 2 / r) = ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2 := by ring
        linarith [mul_nonneg hr.1.le (sq_nonneg ‖deriv Wn r‖)]
      nlinarith only [hmono, hn_sq_pos]
    linarith
  have hWn_lt1 : radL2 Wn < 1 := by
    rw [radL2, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)) hWn_sq_lt1
  have hj_Wn_le_n : Real.sqrt (dirichletSq n) * radL2 Wn ≤ (n : ℝ) := by
    have h1 := dirichletSq_mul_radL2Sq_le n hWn_sm hWn0 hWn1
    rw [hEWn] at h1
    have hsq : (Real.sqrt (dirichletSq n) * radL2 Wn) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hWn_nn : 0 ≤ radL2Sq Wn :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
      rw [mul_pow, Real.sq_sqrt hj_pos.le, radL2, Real.sq_sqrt hWn_nn]
      exact h1
    nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg (dirichletSq n)) (Real.sqrt_nonneg (radL2Sq Wn)), hn_pos]
  have hb1_ge_j : Real.sqrt (dirichletSq n) ≤ b1 := by
    -- `n² = -⟨Omn, Wn⟩ ≤ radL2 Omn * radL2 Wn = n * b1 * radL2 Wn`, and `√(dirichletSq n) * radL2 Wn ≤ n`!
    have hIBP := besselD_ibp_self n hWn_sm hWn0 hWn1
    rw [hEWn] at hIBP
    have hcongr : (∫ r in Set.Ioo (0 : ℝ) 1, -((r : ℂ) * besselD n Wn r * conj (Wn r))) =
        -(∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Omn r * conj (Wn r)) := by
      rw [MeasureTheory.integral_neg]
      congr 1
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [(hEqs_n r hr).1]
    rw [hcongr] at hIBP
    have hcs := rad_cauchy_schwarz hOmn_sm.continuous hWn_sm.continuous
    have hn2_le : (n : ℝ) ^ 2 ≤ radL2 Omn * radL2 Wn := by
      have hnorm : ‖-(∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Omn r * conj (Wn r))‖ = (n : ℝ) ^ 2 := by
        rw [hIBP, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_sq_pos]
      rw [norm_neg] at hnorm
      linarith
    have hWn_pos : 0 < radL2 Wn := by
      by_contra h0; push Not at h0
      have h0' : radL2 Wn = 0 := le_antisymm h0 (Real.sqrt_nonneg _)
      rw [h0', mul_zero] at hn2_le; linarith
    have hb1_eq : radL2 Omn = (n : ℝ) * b1 := by dsimp only [b1]; field_simp [hn_pos.ne']
    rw [hb1_eq] at hn2_le
    have hmul : (n : ℝ) * Real.sqrt (dirichletSq n) * radL2 Wn ≤ (n : ℝ) * b1 * radL2 Wn := by
      calc (n : ℝ) * Real.sqrt (dirichletSq n) * radL2 Wn
          = (n : ℝ) * (Real.sqrt (dirichletSq n) * radL2 Wn) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hj_Wn_le_n hn_pos.le
        _ = (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) * b1 * radL2 Wn := hn2_le
    have : (n : ℝ) * Real.sqrt (dirichletSq n) ≤ (n : ℝ) * b1 := le_of_mul_le_mul_right hmul hWn_pos
    exact le_of_mul_le_mul_left this hn_pos
  -- Bound 2: Pair the second equation of (5.2) with `Yn` -> `dirichletSq n * u1 < 4 * κ` and `κ * speedDistance c * u1 ≤ 4 * κ`!
  have hY_pair : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Yn r) * conj (Yn r)) =
      -((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Yn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Yn r‖ ^ 2 : ℝ) : ℂ) +
      4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r) := by
    have hcongr : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Yn r) * conj (Yn r)) =
        ∫ r in Set.Ioo (0 : ℝ) 1, ((r : ℂ) * besselD n Yn r * conj (Yn r) +
          4 * Complex.I * (κ : ℂ) * ((r : ℂ) * Wn r * conj (Yn r))) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [(hEqs_n r hr).2.2]; ring
    obtain ⟨_, _, _, hDY_int⟩ := smooth_radial_integrable n hYn_sm hYn_sm hYn0 hYn0
    have hWY_int : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * Wn r * conj (Yn r)) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by have := hWn_sm.continuous; have := hYn_sm.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [hcongr, MeasureTheory.integral_add hDY_int (hWY_int.const_mul _), MeasureTheory.integral_const_mul]
    have hIBP_Y := besselD_ibp_self n hYn_sm hYn0 hYn1
    rw [MeasureTheory.integral_neg] at hIBP_Y
    have hDY_eq : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * besselD n Yn r * conj (Yn r)) =
        -((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Yn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Yn r‖ ^ 2 : ℝ) : ℂ) :=
      neg_eq_iff_eq_neg.mp hIBP_Y
    rw [hDY_eq]
  have hY_lhs_eval : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Yn r) * conj (Yn r)) =
      Complex.I * ((κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) : ℝ) : ℂ) := by
    have hpt : ∀ r : ℝ, (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Yn r) * conj (Yn r) =
        (Complex.I * (κ : ℂ)) * (((1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) : ℝ) : ℂ) := fun r => by
      have hmc : Yn r * conj (Yn r) = ((‖Yn r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Yn r) * conj (Yn r)
          = (Complex.I * (κ : ℂ)) * ((1 - r ^ 2 - c : ℝ) : ℂ) * ((r : ℂ) * (Yn r * conj (Yn r))) := by ring
        _ = (Complex.I * (κ : ℂ)) * (((1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) : ℝ) : ℂ) := by rw [hmc]; push_cast; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    have hof : (∫ a in Set.Ioo (0 : ℝ) 1, (((1 - a ^ 2 - c) * (a * ‖Yn a‖ ^ 2) : ℝ) : ℂ)) =
        ((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]; push_cast; ring
  have hWY_cs : ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ ≤ radL2 Wn * u1 :=
    rad_cauchy_schwarz hWn_sm.continuous hYn_sm.continuous
  have hju_lt : dirichletSq n * u1 < 4 * κ := by
    have hre := congr_arg Complex.re hY_pair
    rw [hY_lhs_eval] at hre
    have hL_re : (Complex.I * ((κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) : ℝ) : ℂ)).re = 0 := by simp
    rw [hL_re] at hre
    have hR_re : (-((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Yn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Yn r‖ ^ 2 : ℝ) : ℂ) +
        4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).re =
        -(∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Yn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Yn r‖ ^ 2) +
        (4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).re := by simp
    rw [hR_re] at hre
    have h4_re : (4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).re ≤
        4 * κ * radL2 Wn * u1 := by
      have h1 : (4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).re ≤
          ‖4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      have hnorm_val : ‖4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ =
          4 * κ * ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
        norm_num
      rw [hnorm_val] at h1
      have h2 := mul_le_mul_of_nonneg_left hWY_cs (by positivity : 0 ≤ 4 * κ)
      linarith only [h1, h2]
    have hdir := dirichletSq_mul_radL2Sq_le n hYn_sm hYn0 hYn1
    have hu1_sq : radL2Sq Yn = u1 ^ 2 := (Real.sq_sqrt (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _))).symm
    rw [hu1_sq] at hdir
    have hle_u2 : dirichletSq n * u1 ^ 2 ≤ 4 * κ * radL2 Wn * u1 := by linarith
    rcases hu1_nn.eq_or_lt with h0 | hu1_pos
    · rw [← h0, mul_zero]; positivity
    · have hle_u : dirichletSq n * u1 ≤ 4 * κ * radL2 Wn := by nlinarith only [hle_u2, hu1_pos]
      have hlt_4k : 4 * κ * radL2 Wn < 4 * κ * 1 := mul_lt_mul_of_pos_left hWn_lt1 (by positivity)
      linarith
  have hdist_le : κ * speedDistance c * u1 ≤ 4 * κ := by
    rcases hu1_nn.eq_or_lt with h0 | hu1_pos
    · rw [← h0, mul_zero]; positivity
    · by_cases hsd : speedDistance c = 0
      · rw [hsd, mul_zero, zero_mul]; positivity
      · have hsd_pos : 0 < speedDistance c :=
          lt_of_le_of_ne (le_max_left 0 _) (Ne.symm hsd)
        have him := congr_arg Complex.im hY_pair
        rw [hY_lhs_eval] at him
        have hL_im : (Complex.I * ((κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) : ℝ) : ℂ)).im =
            κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) := by simp
        have hR_im : (-((∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv Yn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Yn r‖ ^ 2 : ℝ) : ℂ) +
            4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).im =
            (4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).im := by simp
        rw [hL_im, hR_im] at him
        have h4_abs : |(4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).im| ≤
            4 * κ * u1 := by
          have h1 : |(4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)).im| ≤
              ‖4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ :=
            Complex.abs_im_le_norm _
          have hnorm_val : ‖4 * Complex.I * (κ : ℂ) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ =
              4 * κ * ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
            norm_num
          rw [hnorm_val] at h1
          have h2 : 4 * κ * ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Yn r)‖ ≤ 4 * κ * (radL2 Wn * u1) :=
            mul_le_mul_of_nonneg_left hWY_cs (by positivity)
          have h3 : radL2 Wn * u1 ≤ 1 * u1 := mul_le_mul_of_nonneg_right hWn_lt1.le hu1_pos.le
          nlinarith only [h1, h2, h3, hκ]
        have hYn_L2_int : MeasureTheory.IntegrableOn (fun r => r * ‖Yn r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
          (Continuous.continuousOn (by have := hYn_sm.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hwtY_int : MeasureTheory.IntegrableOn (fun r => (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
          (Continuous.continuousOn (by have := hYn_sm.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hsd_sq : κ * speedDistance c * u1 ^ 2 ≤
            |κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2)| := by
          have hu1_sq : radL2Sq Yn = u1 ^ 2 :=
            (Real.sq_sqrt (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _))).symm
          have hc_cases : c < 0 ∨ 1 < c := by
            unfold speedDistance at hsd_pos
            rcases lt_or_ge c 0 with hlt | hge
            · exact Or.inl hlt
            · rcases lt_or_ge 1 c with hgt | hle
              · exact Or.inr hgt
              · exfalso
                have : max 0 (max (-c) (c - 1)) = 0 := max_eq_left (max_le (by linarith) (by linarith))
                linarith
          rcases hc_cases with hc0 | hc1
          · have hsd_eq : speedDistance c = -c := by
              unfold speedDistance
              rw [max_eq_left (by linarith : c - 1 ≤ -c), max_eq_right (by linarith : 0 ≤ -c)]
            have hmono : (-c) * radL2Sq Yn ≤ ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2) := by
              rw [radL2Sq, ← MeasureTheory.integral_const_mul]
              refine MeasureTheory.setIntegral_mono_on (hYn_L2_int.const_mul _) hwtY_int measurableSet_Ioo fun r hr => ?_
              have h1 : -c ≤ 1 - r ^ 2 - c := by nlinarith [hr.1, hr.2]
              exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hr.1.le (sq_nonneg _))
            rw [hsd_eq, ← hu1_sq]
            have h1 := mul_le_mul_of_nonneg_left hmono hκ.le
            exact le_trans (by linarith) (le_abs_self _)
          · have hsd_eq : speedDistance c = c - 1 := by
              unfold speedDistance
              rw [max_eq_right (by linarith : -c ≤ c - 1), max_eq_right (by linarith : 0 ≤ c - 1)]
            have hmono : (c - 1) * radL2Sq Yn ≤ -(∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2)) := by
              rw [radL2Sq, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
              refine MeasureTheory.setIntegral_mono_on (hYn_L2_int.const_mul _) hwtY_int.neg measurableSet_Ioo fun r hr => ?_
              have h1 : c - 1 ≤ -(1 - r ^ 2 - c) := by nlinarith [hr.1]
              have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hr.1.le (sq_nonneg ‖Yn r‖))
              linarith
            rw [hsd_eq, ← hu1_sq]
            have h1 := mul_le_mul_of_nonneg_left hmono hκ.le
            have h2 : -(κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2)) ≤
                |κ * ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖Yn r‖ ^ 2)| := neg_le_abs _
            linarith
        have hle_u2 : κ * speedDistance c * u1 ^ 2 ≤ 4 * κ * u1 := by rw [him] at hsd_sq; linarith
        nlinarith only [hle_u2, hu1_pos]
  -- Bound 3: Pair the first equation of (5.2) with `Wn` -> `n b1² ≤ κ + u1 b1` and speed bounds!
  have hOm_pair :
      Complex.I * (κ : ℂ) * (-((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) : ℝ) : ℂ) +
        2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)) =
      ((radL2Sq Omn : ℝ) : ℂ) + (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Yn r * conj (Omn r)) -
        4 * Complex.I * (κ : ℂ) * ((radL2Sq Wn : ℝ) : ℂ) := by
    have hL_eq : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Omn r) * conj (Wn r)) =
        Complex.I * (κ : ℂ) * (-((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) : ℝ) : ℂ) +
          2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)) := by
      have h1 : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Omn r) * conj (Wn r)) =
          (Complex.I * (κ : ℂ)) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * besselD n Wn r * conj (Wn r) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [(hEqs_n r hr).1]; ring
      rw [h1, (besselD_ibp_weight n c hWn_sm hWn0 hWn1).1]
    have hR_eq : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (besselD n (fun t => Omn t + Yn t) r - 4 * Complex.I * (κ : ℂ) * Wn r) * conj (Wn r)) =
        ((radL2Sq Omn : ℝ) : ℂ) + (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Yn r * conj (Omn r)) -
          4 * Complex.I * (κ : ℂ) * ((radL2Sq Wn : ℝ) : ℂ) := by
      obtain ⟨_, _, _, hDomY_int⟩ := smooth_radial_integrable n (hOmn_sm.add hYn_sm) hWn_sm (by simp [hOmn0, hYn0]) hWn0
      have hWW_int : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * Wn r * conj (Wn r)) (Set.Ioo (0 : ℝ) 1) :=
        (Continuous.continuousOn (by have := hWn_sm.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hsub : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (besselD n (fun t => Omn t + Yn t) r - 4 * Complex.I * (κ : ℂ) * Wn r) * conj (Wn r)) =
          (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * besselD n (fun t => Omn t + Yn t) r * conj (Wn r)) -
          (4 * Complex.I * (κ : ℂ)) * ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Wn r) := by
        have h1 : (fun r : ℝ => (r : ℂ) * (besselD n (fun t => Omn t + Yn t) r - 4 * Complex.I * (κ : ℂ) * Wn r) * conj (Wn r)) =
            fun r : ℝ => (r : ℂ) * besselD n (fun t => Omn t + Yn t) r * conj (Wn r) -
              (4 * Complex.I * (κ : ℂ)) * ((r : ℂ) * Wn r * conj (Wn r)) := by ext r; ring
        rw [h1, MeasureTheory.integral_sub hDomY_int (hWW_int.const_mul _), MeasureTheory.integral_const_mul]
      rw [hsub, besselD_ibp_sym n (hOmn_sm.add hYn_sm) hWn_sm (by simp [hOmn0, hYn0]) hWn0 hWn1 hWn1']
      have hterm1 : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Omn r + Yn r) * conj (besselD n Wn r)) =
          ((radL2Sq Omn : ℝ) : ℂ) + ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Yn r * conj (Omn r) := by
        have hcongr : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * (Omn r + Yn r) * conj (besselD n Wn r)) =
            ∫ r in Set.Ioo (0 : ℝ) 1, (((r * ‖Omn r‖ ^ 2 : ℝ) : ℂ) + (r : ℂ) * Yn r * conj (Omn r)) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [← (hEqs_n r hr).1]
          have hmc : Omn r * conj (Omn r) = ((‖Omn r‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (r : ℂ) * (Omn r + Yn r) * conj (Omn r)
              = (r : ℂ) * (Omn r * conj (Omn r)) + (r : ℂ) * Yn r * conj (Omn r) := by ring
            _ = ((r * ‖Omn r‖ ^ 2 : ℝ) : ℂ) + (r : ℂ) * Yn r * conj (Omn r) := by rw [hmc]; push_cast; ring
        have hint_a : MeasureTheory.IntegrableOn (fun r => ((r * ‖Omn r‖ ^ 2 : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) :=
          (Continuous.continuousOn (by have := hOmn_sm.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hint_b : MeasureTheory.IntegrableOn (fun r : ℝ => (r : ℂ) * Yn r * conj (Omn r)) (Set.Ioo (0 : ℝ) 1) :=
          (Continuous.continuousOn (by have := hYn_sm.continuous; have := hOmn_sm.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [hcongr, MeasureTheory.integral_add hint_a hint_b]
        congr 1
        unfold radL2Sq
        exact integral_ofReal
      have hterm2 : (∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Wn r * conj (Wn r)) = ((radL2Sq Wn : ℝ) : ℂ) := by
        have hpt : ∀ r : ℝ, (r : ℂ) * Wn r * conj (Wn r) = ((r * ‖Wn r‖ ^ 2 : ℝ) : ℂ) := fun r => by
          have hmc : Wn r * conj (Wn r) = ((‖Wn r‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (r : ℂ) * Wn r * conj (Wn r) = (r : ℂ) * (Wn r * conj (Wn r)) := by ring
            _ = ((r * ‖Wn r‖ ^ 2 : ℝ) : ℂ) := by rw [hmc]; push_cast; rfl
        simp_rw [hpt]
        unfold radL2Sq
        exact integral_ofReal
      rw [hterm1, hterm2]
    rw [← hL_eq, ← hR_eq]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [(hEqs_n r hr).2.1]
  -- Bound `‖2 ∫ r² Wn' conj Wn‖ ≤ n` (i.e., `n |P| ≤ 1`)!
  have hP_bound : ‖2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖ ≤ (n : ℝ) := by
    have h1 : ‖2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖ =
        2 * ‖∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖ := by
      rw [norm_mul]; norm_num
    rw [h1]
    have h2 : ‖∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖ ≤
        ∫ r in Set.Ioo (0 : ℝ) 1, ‖((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hint_P : MeasureTheory.IntegrableOn (fun r : ℝ => ‖((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖) (Set.Ioo (0 : ℝ) 1) :=
      (Continuous.continuousOn (by have := hWn_sm.continuous; have := (contDiff_infty_iff_deriv.mp hWn_sm).2.continuous; fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h3 : (∫ r in Set.Ioo (0 : ℝ) 1, ‖((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)‖) ≤
        (1 / (2 * (n : ℝ))) * (n : ℝ) ^ 2 := by
      rw [← hEWn, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on hint_P (hWn_E_int.const_mul _) measurableSet_Ioo fun r hr => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), Complex.norm_conj]
      have hAM : 2 * (n : ℝ) * r ^ 2 * ‖deriv Wn r‖ * ‖Wn r‖ ≤
          r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2 := by
        have h0 : 0 ≤ (Real.sqrt r * ‖deriv Wn r‖ - ((n : ℝ) / Real.sqrt r) * ‖Wn r‖) ^ 2 := sq_nonneg _
        have hrt : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.1.le
        have hrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
        have hcancel : Real.sqrt r * ((n : ℝ) / Real.sqrt r) = (n : ℝ) := by field_simp [hrt_pos.ne']
        have hdivsq : ((n : ℝ) / Real.sqrt r) ^ 2 = (n : ℝ) ^ 2 / r := by rw [div_pow, hrt]
        have hexp : 2 * (n : ℝ) * ‖deriv Wn r‖ * ‖Wn r‖ ≤ r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2 := by
          have : (Real.sqrt r * ‖deriv Wn r‖ - ((n : ℝ) / Real.sqrt r) * ‖Wn r‖) ^ 2 =
              (Real.sqrt r) ^ 2 * ‖deriv Wn r‖ ^ 2 - 2 * (Real.sqrt r * ((n : ℝ) / Real.sqrt r)) * (‖deriv Wn r‖ * ‖Wn r‖) +
              ((n : ℝ) / Real.sqrt r) ^ 2 * ‖Wn r‖ ^ 2 := by ring
          rw [hrt, hcancel, hdivsq] at this; linarith
        have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        have hle : 2 * (n : ℝ) * r ^ 2 * ‖deriv Wn r‖ * ‖Wn r‖ ≤ 2 * (n : ℝ) * 1 * ‖deriv Wn r‖ * ‖Wn r‖ := by
          have : 0 ≤ 2 * (n : ℝ) * ‖deriv Wn r‖ * ‖Wn r‖ := by positivity
          nlinarith
        linarith
      have hinv := mul_le_mul_of_nonneg_left hAM (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
      have hlhs : 1 / (2 * (n : ℝ)) * (2 * (n : ℝ) * r ^ 2 * ‖deriv Wn r‖ * ‖Wn r‖) =
          r ^ 2 * ‖deriv Wn r‖ * ‖Wn r‖ := by field_simp [hn_pos.ne']
      linarith
    have h4 : 2 * ((1 / (2 * (n : ℝ))) * (n : ℝ) ^ 2) = (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have hYOm_cs : ‖∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Yn r * conj (Omn r)‖ ≤ u1 * ((n : ℝ) * b1) := by
    have h1 := rad_cauchy_schwarz hYn_sm.continuous hOmn_sm.continuous
    have hb1_eq : radL2 Omn = (n : ℝ) * b1 := by dsimp only [b1]; field_simp [hn_pos.ne']
    rwa [hb1_eq] at h1
  have hOm_sq : radL2Sq Omn = (n : ℝ) ^ 2 * b1 ^ 2 := by
    have h1 : radL2Sq Omn = (radL2 Omn) ^ 2 :=
      (Real.sq_sqrt (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _))).symm
    have hb1_eq : radL2 Omn = (n : ℝ) * b1 := by dsimp only [b1]; field_simp [hn_pos.ne']
    rw [h1, hb1_eq]; ring
  -- Real part of `hOm_pair` gives `n * b1 ^ 2 ≤ κ + u1 * b1`!
  have hnb : (n : ℝ) * b1 ^ 2 ≤ κ + u1 * b1 := by
    have hre := congr_arg Complex.re hOm_pair
    set ZP : ℂ := 2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)
    set ZYO : ℂ := ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Yn r * conj (Omn r)
    have hL_re : (Complex.I * (κ : ℂ) * (-((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) : ℝ) : ℂ) + ZP)).re =
        -(κ * ZP.im) := by simp
    have hR_re : (((radL2Sq Omn : ℝ) : ℂ) + ZYO - 4 * Complex.I * (κ : ℂ) * ((radL2Sq Wn : ℝ) : ℂ)).re =
        radL2Sq Omn + ZYO.re := by simp
    rw [hL_re, hR_re, hOm_sq] at hre
    have hZP_im : -(κ * ZP.im) ≤ κ * (n : ℝ) := by
      have h1 : |ZP.im| ≤ (n : ℝ) := le_trans (Complex.abs_im_le_norm ZP) hP_bound
      have h2 : -ZP.im ≤ (n : ℝ) := by linarith [(abs_le.mp h1).1]
      have := mul_le_mul_of_nonneg_left h2 hκ.le
      linarith
    have hZYO_re : -ZYO.re ≤ u1 * ((n : ℝ) * b1) := by
      have h1 : |ZYO.re| ≤ u1 * ((n : ℝ) * b1) := le_trans (Complex.abs_re_le_norm ZYO) hYOm_cs
      linarith [(abs_le.mp h1).1]
    have hn2_b1 : (n : ℝ) ^ 2 * b1 ^ 2 ≤ κ * (n : ℝ) + u1 * ((n : ℝ) * b1) := by linarith
    have : (n : ℝ) * ((n : ℝ) * b1 ^ 2) ≤ (n : ℝ) * (κ + u1 * b1) := by linarith
    exact le_of_mul_le_mul_left this hn_pos
  -- Imaginary part of `hOm_pair` gives `-2 / n² - u1 * b1 / (n * κ) ≤ c ≤ 1 + u1 * b1 / (n * κ)`!
  have hc_bounds : -2 / (n : ℝ) ^ 2 - u1 * b1 / ((n : ℝ) * κ) ≤ c ∧
      c ≤ 1 + u1 * b1 / ((n : ℝ) * κ) := by
    have him := congr_arg Complex.im hOm_pair
    set ZP : ℂ := 2 * ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) * deriv Wn r * conj (Wn r)
    set ZYO : ℂ := ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) * Yn r * conj (Omn r)
    have hL_im : (Complex.I * (κ : ℂ) * (-((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) : ℝ) : ℂ) + ZP)).im =
        κ * (-(∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) + ZP.re) := by
      simp
    have hR_im : (((radL2Sq Omn : ℝ) : ℂ) + ZYO - 4 * Complex.I * (κ : ℂ) * ((radL2Sq Wn : ℝ) : ℂ)).im =
        ZYO.im - 4 * κ * radL2Sq Wn := by simp
    rw [hL_im, hR_im, (besselD_ibp_weight n c hWn_sm hWn0 hWn1).2] at him
    -- Split `∫ (1 - r² - c) E = ∫ (1 - r²) E - c * n²`!
    have hV_int : MeasureTheory.IntegrableOn (fun r => (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
      refine hWn_E_int.norm.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hWn_E_int.aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by nlinarith [hr.1, hr.2] : 0 ≤ 1 - r ^ 2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hr.1])
    have hsplit_c : (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) =
        (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) -
        c * (n : ℝ) ^ 2 := by
      have hpt : ∀ r : ℝ, (1 - r ^ 2 - c) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) =
          (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) -
          c * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) := fun r => by ring
      simp_rw [hpt]
      rw [MeasureTheory.integral_sub hV_int (hWn_E_int.const_mul c), MeasureTheory.integral_const_mul, hEWn]
    rw [hsplit_c] at him
    -- Rearrange: `κ * c * n² = κ * (∫ (1 - r²) E - 2 * radL2Sq Wn) + ZYO.im`!
    have hV_nonneg : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr =>
        mul_nonneg (by nlinarith [hr.1, hr.2])
          (add_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (mul_nonneg (div_nonneg (sq_nonneg _) hr.1.le) (sq_nonneg _)))
    have hV_le_n2 : (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) ≤ (n : ℝ) ^ 2 := by
      conv_rhs => rw [← hEWn]
      refine MeasureTheory.setIntegral_mono_on hV_int hWn_E_int measurableSet_Ioo fun r hr => ?_
      exact mul_le_of_le_one_left
        (add_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (mul_nonneg (div_nonneg (sq_nonneg _) hr.1.le) (sq_nonneg _)))
        (show 1 - r ^ 2 ≤ 1 by nlinarith [hr.1])
    have hWn_nn : 0 ≤ radL2Sq Wn :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr => mul_nonneg hr.1.le (sq_nonneg _)
    have hZYO_im : |ZYO.im| ≤ u1 * ((n : ℝ) * b1) :=
      le_trans (Complex.abs_im_le_norm ZYO) hYOm_cs
    have hκn2_pos : 0 < κ * (n : ℝ) ^ 2 := mul_pos hκ hn_sq_pos
    have hcore : κ * (n : ℝ) ^ 2 * c =
        κ * (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) -
        2 * κ * radL2Sq Wn + ZYO.im := by linarith
    constructor
    · have hlo : -(2 * κ) - u1 * ((n : ℝ) * b1) ≤ κ * (n : ℝ) ^ 2 * c := by
        have h1 : -(u1 * ((n : ℝ) * b1)) ≤ ZYO.im := (abs_le.mp hZYO_im).1
        have h2 : 2 * κ * radL2Sq Wn ≤ 2 * κ := by nlinarith only [hκ, hWn_sq_lt1]
        have h3 : 0 ≤ κ * (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) :=
          mul_nonneg hκ.le hV_nonneg
        linarith
      have hdiv : (κ * (n : ℝ) ^ 2) * (-2 / (n : ℝ) ^ 2 - u1 * b1 / ((n : ℝ) * κ)) =
          -(2 * κ) - u1 * ((n : ℝ) * b1) := by field_simp [hκ.ne', hn_pos.ne']
      have : (κ * (n : ℝ) ^ 2) * (-2 / (n : ℝ) ^ 2 - u1 * b1 / ((n : ℝ) * κ)) ≤ (κ * (n : ℝ) ^ 2) * c := by linarith
      exact le_of_mul_le_mul_left this hκn2_pos
    · have hhi : κ * (n : ℝ) ^ 2 * c ≤ κ * (n : ℝ) ^ 2 + u1 * ((n : ℝ) * b1) := by
        have h1 : ZYO.im ≤ u1 * ((n : ℝ) * b1) := (abs_le.mp hZYO_im).2
        have h2 : 0 ≤ 2 * κ * radL2Sq Wn := by positivity
        have h3 : κ * (∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (r * ‖deriv Wn r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖Wn r‖ ^ 2)) ≤ κ * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hV_le_n2 hκ.le
        linarith
      have hdiv : (κ * (n : ℝ) ^ 2) * (1 + u1 * b1 / ((n : ℝ) * κ)) =
          κ * (n : ℝ) ^ 2 + u1 * ((n : ℝ) * b1) := by field_simp [hκ.ne', hn_pos.ne']
      have : (κ * (n : ℝ) ^ 2) * c ≤ (κ * (n : ℝ) ^ 2) * (1 + u1 * b1 / ((n : ℝ) * κ)) := by linarith
      exact le_of_mul_le_mul_left this hκn2_pos
  exact ⟨b1, u1, hb1_ge_j, hj_ge_n, hu1_nn, hnb, hju_lt, hc_bounds.1, hc_bounds.2, hdist_le⟩

/-! ## 4. Main Theorem of Section 5: Lemma 5.1 -/

/-- **Lemma 5.1 (`limit`)**: For `κ ≥ 0` and `σ ∈ iℝ`, any solution of the limiting disk
    problem (5.1) vanishes identically (`a = 0 ∧ w = 0`). -/
theorem lemma_5_1_limit
    {hCWZ : CWZGoelInputs} (hPDE : StandardPDEInputs hCWZ) (hCh : ChandlerInputs)
    {κ : ℝ} {σ : ℂ} {a : DiscVector2} {w π : DiscScalar} {d0 : ℂ}
    (hκ : 0 ≤ κ) (hσ : σ.re = 0) (hSol : LimitingDiskSol κ σ a w π d0) :
    a = 0 ∧ w = 0 := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · exact hPDE.disc_zero_kappa_inj σ a w π d0 hσ hSol
  · by_contra hne
    have hor : a ≠ 0 ∨ w ≠ 0 := by tauto
    rcases hPDE.limiting_disk_angular_mode κ σ a w π d0 hκ_pos hσ hSol hor with h_n0 | h_n1
    · -- Angular order `n = 0`: apply Chandler `zeroNonzero` at `l = 0`!
      obtain ⟨Q, hQ_sm, hQ_ne, hQ_eq, hQ_int⟩ := h_n0
      exact hCh.zeroNonzero κ (-(σ.im / κ)) Q hκ_pos hQ_sm hQ_ne hQ_eq hQ_int
    · -- Angular order `n ≥ 1`: prove (5.5)--(5.6) directly from (5.2), then apply Frobenius/Teschl + Chandler!
      obtain ⟨n, W, Ω₁, Y, hn, hSys⟩ := h_n1
      obtain ⟨b1, u1, hb_ge_j, hj_ge_n, hu1_nn, hnb, hju, hc_lo, hc_hi, hdist⟩ :=
        limiting_radial_parameter_bounds hn hκ_pos hSys
      obtain ⟨q₀, v₀, F₀, hv₀, hq0_mem, hq0_ne, _, _, hq₀_an, _, _, _, _, hF₀_an, hF₀_0, hgerm,
        l0, hl0, qreg, qwall, hreg_sol, hwall_sol, hreg_lim1, hreg_wall_lim2⟩ :=
        hPDE.frobenius_ode_continuation n κ (-(σ.im / κ)) W Ω₁ Y hn hκ_pos hSys
      by_cases hκ10 : κ ≤ 10000
      · exact bounded_kappa_contradiction hCh hn hκ_pos hκ10 hb_ge_j hj_ge_n hu1_nn hnb hju
          hc_lo hc_hi hdist hq0_mem hq0_ne
      · push Not at hκ10
        exact large_kappa_contradiction hCh hn hκ10.le hl0 hv₀ hb_ge_j hj_ge_n hu1_nn hnb hju
          hc_lo hc_hi hdist hq₀_an hF₀_an hF₀_0 hgerm hreg_sol hwall_sol hreg_lim1 hreg_wall_lim2

end PipePeakGrowth
