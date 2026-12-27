-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted pipe/disc/contour definitions from J. Chandler (Zenodo 25445398, Apache-2.0) for Lean v4.37.1 module format.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions and Theorem-Parameter Input Structures

*Worst-Case Energy Growth in Linearized Pipe Flow Proven to Scale as the Reynolds Number Squared*

Defines pipe geometries (`𝔻 × ℝ` and `𝔻 × ℝ/(bℤ)`, `b ≥ 1`), unnormalized complex `L²`, weak
no-slip Sobolev spaces `H¹₀` and `H² ∩ H¹₀`, solenoidal space `ℋ`, Stokes operator `A = -ℙ Δ`,
linearized generator `ℒ_ν`, semigroup `S_ν(t)`, resolvent `(s - ℒ_ν)⁻¹`, nonlinear strong
solutions (1.1), scaled/limiting disk systems (6.2)/(5.1), Chandler's six-state and contour
objects, and explicit parameter records (`CWZGoelInputs`, `StandardPDEInputs`,
`NonlinearPDEInputs`, `ChandlerInputs`) combining cited external inputs and assumed paper steps.
-/

@[expose] public section

noncomputable section

namespace PipePeakGrowth

open MeasureTheory Set Filter ComplexConjugate
open scoped Classical ContDiff ENNReal NNReal Topology InnerProductSpace BigOperators

/-! ## 1. Pipe and Disk Geometry, Unnormalized Volume Measure, and Base Flow -/

abbrev Point := Fin 3 → ℝ
abbrev Vector3 := EuclideanSpace ℂ (Fin 3)
/-- Open unit pipe cross-section `{x ∈ ℝ³ | x₁² + x₂² < 1}`. -/
def pipe : Set Point := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
/-- Laminar Hagen--Poiseuille profile `V(r) = 1 - r²`. -/
def baseProfile (r : ℝ) : ℝ := 1 - r ^ 2
/-- Laminar base velocity field `(1 - x₁² - x₂²) e_z`. -/
def baseFlow (x : Point) : Vector3 :=
  EuclideanSpace.single 2 ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ)
/-- Radial-weighted transverse component `W(u) = x · u_⊥ = x₁ u₁ + x₂ u₂`. -/
def Wfield (x : Point) (v : Vector3) : ℂ := (x 0 : ℂ) * v 0 + (x 1 : ℂ) * v 1

/-- Pipe axial geometry: either the infinite line `Z = ℝ` or a circle `Z = ℝ/(bℤ)` with `b ≥ 1`. -/
inductive Pipe
  | infinite
  | periodic (b : ℝ) (hb : 1 ≤ b)

/-- Fundamental spatial cell of a pipe. -/
def Pipe.cell : Pipe → Set Point
  | .infinite => pipe
  | .periodic b _ => {x ∈ pipe | x 2 ∈ Set.Ico 0 b}

/-- Unnormalized Lebesgue volume measure on `Ω = 𝔻 × Z`. -/
def Pipe.μ (P : Pipe) : Measure Point := volume.restrict P.cell
/-- Complex `L²(Ω)³` velocity space with unnormalized volume measure. -/
abbrev Velocity (P : Pipe) := Lp Vector3 2 P.μ

/-- Smooth test functions on `Ω` (compactly supported on the line, `b`-periodic on the circle). -/
def Test (P : Pipe) (φ : Point → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ match P with
    | .infinite => HasCompactSupport φ
    | .periodic b _ => Function.Periodic φ (Pi.single 2 b)

/-- Classical `i`-th partial derivative of a scalar function on `ℝ³`. -/
def partialD (i : Fin 3) (φ : Point → ℂ) (x : Point) : ℂ := fderiv ℝ φ x (Pi.single i 1)
/-- Gradients of `H¹` potentials on `Ω` (periodic across ends of a periodic cell). -/
def Gradient {P : Pipe} (g : Velocity P) : Prop :=
  ∃ f : Lp ℂ 2 P.μ, ∀ φ, Test P φ → tsupport φ ⊆ pipe → ∀ i : Fin 3,
    (∫ x, φ x * g x i ∂P.μ) = -(∫ x, partialD i φ x * f x ∂P.μ)
/-- Orthogonal complement in `L²(Ω)³` of `H¹` gradients (incompressibility + zero normal trace). -/
def Solenoidal {P : Pipe} (u : Velocity P) : Prop :=
  ∀ g : Velocity P, Gradient g → inner ℂ g u = 0

/-- The solenoidal Hilbert space `ℋ` as a closed subspace of `Velocity P`. -/
def solenoidalSubmodule (P : Pipe) : Submodule ℂ (Velocity P) where
  carrier := {u | Solenoidal u}
  add_mem' := fun hu hv g hg => by rw [inner_add_right, hu g hg, hv g hg, add_zero]
  zero_mem' := fun g _ => inner_zero_right g
  smul_mem' := fun c u hu g hg => by rw [inner_smul_right, hu g hg, mul_zero]

lemma isClosed_solenoidal (P : Pipe) : IsClosed (solenoidalSubmodule P : Set (Velocity P)) := by
  have h : (solenoidalSubmodule P : Set (Velocity P)) =
      ⋂ (g : {g : Velocity P // Gradient g}), {u : Velocity P | inner ℂ g.1 u = 0} :=
    Set.ext fun _ => ⟨fun hu => Set.mem_iInter.2 fun g => hu g.1 g.2,
      fun hu g hg => Set.mem_iInter.1 hu ⟨g, hg⟩⟩
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const.inner continuous_id) continuous_const

instance instCompleteSpaceSolenoidal (P : Pipe) : CompleteSpace (solenoidalSubmodule P) :=
  (isClosed_solenoidal P).completeSpace_coe
/-- Concrete solenoidal Hilbert space `ℋ` for pipe `P`. -/
abbrev SolenoidalSpace (P : Pipe) := solenoidalSubmodule P

/-! ## 2. Weak Derivatives, No-Slip Sobolev Spaces `H¹₀`, `H² ∩ H¹₀`, and Real Fields -/

/-- Weak `i`-th partial derivative in `L²(Ω)³` (`wall = True` enforces zero boundary trace). -/
def WeakD {P : Pipe} (wall : Prop) (i : Fin 3) (u v : Velocity P) : Prop :=
  ∀ φ, Test P φ → (wall ∨ tsupport φ ⊆ pipe) → ∀ j : Fin 3,
    (∫ x, φ x * v x j ∂P.μ) = -(∫ x, partialD i φ x * u x j ∂P.μ)
/-- Membership in `H¹₀(Ω)³`. -/
def InH10 (P : Pipe) (u : Velocity P) : Prop :=
  ∃ d : Fin 3 → Velocity P, ∀ i : Fin 3, WeakD True i u (d i)
/-- Membership in `H²(Ω)³ ∩ H¹₀(Ω)³`. -/
def InH2 (P : Pipe) (u : Velocity P) : Prop :=
  ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
    (∀ i : Fin 3, WeakD True i u (d i)) ∧ (∀ i j : Fin 3, WeakD False j (d i) (dd i j))
/-- Canonical weak first derivative (unique on `InH10`). -/
def weakD1 (P : Pipe) (u : Velocity P) (i : Fin 3) : Velocity P :=
  if h : ∃ v : Velocity P, WeakD True i u v then Classical.choose h else 0
/-- Canonical weak second derivative (unique on `InH2`). -/
def weakD2 (P : Pipe) (u : Velocity P) (i j : Fin 3) : Velocity P :=
  if h : ∃ w : Velocity P, WeakD False j (weakD1 P u i) w then Classical.choose h else 0
/-- Homogeneous `H¹` seminorm `‖∇u‖₂`. -/
def normGrad (P : Pipe) (u : Velocity P) : ℝ := Real.sqrt (∑ i : Fin 3, ‖weakD1 P u i‖ ^ 2)
/-- Inhomogeneous `H¹` norm `‖u‖_{H¹}`. -/
def normH1 (P : Pipe) (u : Velocity P) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 + ∑ i : Fin 3, ‖weakD1 P u i‖ ^ 2)
/-- Inhomogeneous `H²` norm `‖u‖_{H²}`. -/
def normH2 (P : Pipe) (u : Velocity P) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 + ∑ i : Fin 3, ‖weakD1 P u i‖ ^ 2 +
    ∑ i : Fin 3, ∑ j : Fin 3, ‖weakD2 P u i j‖ ^ 2)
/-- Real-valued velocity fields inside complex `L²(Ω)³`. -/
def IsRealField (P : Pipe) (u : Velocity P) : Prop := ∀ᵐ x ∂P.μ, ∀ j : Fin 3, (u x j).im = 0
/-- Periodic lift of a point into the fundamental cell (identity on the infinite pipe). -/
def Pipe.liftPoint : Pipe → Point → Point
  | .infinite, x => x
  | .periodic b _, x => ![x 0, x 1, x 2 - b * (⌊x 2 / b⌋ : ℝ)]
def slabL2Sq (P : Pipe) (a c : ℝ) (u : Velocity P) : ℝ :=
  ∫ x in {x ∈ pipe | x 2 ∈ Set.Icc a c}, ‖u (P.liftPoint x)‖ ^ 2
def slabH1Sq (P : Pipe) (a c : ℝ) (u : Velocity P) : ℝ :=
  slabL2Sq P a c u + ∑ i : Fin 3, slabL2Sq P a c (weakD1 P u i)
def slabH2Sq (P : Pipe) (a c : ℝ) (u : Velocity P) : ℝ :=
  slabH1Sq P a c u + ∑ i : Fin 3, ∑ j : Fin 3, slabL2Sq P a c (weakD2 P u i j)
/-- Concrete transport-Stokes real inner product `|Re ⟨V ∂_z v, A v⟩|` for Lemma 8.1. -/
def transportStokesPair (P : Pipe) (v Av : Velocity P) : ℝ :=
  |(∫ x, inner ℂ ((baseFlow x 2) • weakD1 P v 2 x) (Av x) ∂P.μ).re|

/-! ## 3. Stokes Operator, Linearized Generator `ℒ_ν`, Semigroup, Resolvent, and Nonlinear Eq. (1.1) -/

/-- Graph of the positive Dirichlet Stokes operator `A = -ℙ Δ` on `ℋ` with domain `H² ∩ H¹₀ ∩ ℋ`. -/
def StokesGraph (P : Pipe) (u g : Velocity P) : Prop :=
  Solenoidal u ∧ Solenoidal g ∧
  ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
    (∀ i : Fin 3, WeakD True i u (d i)) ∧
    (∀ i j : Fin 3, WeakD False j (d i) (dd i j)) ∧
    ∀ v : Velocity P, Solenoidal v →
      (∫ x, inner ℂ (v x) (g x) ∂P.μ) =
        -(∫ x, inner ℂ (v x) (∑ i : Fin 3, dd i i x) ∂P.μ)

/-- Graph of the linearized Hagen--Poiseuille operator
    `ℒ_ν u = -ν A u - ℙ(V ∂_z u - 2 W(u) e_z)` on `ℋ` with domain `D(A) = H² ∩ H¹₀ ∩ ℋ`. -/
def Generator (P : Pipe) (ν : ℝ) (u g : Velocity P) : Prop :=
  Solenoidal u ∧ Solenoidal g ∧
  ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
    (∀ i : Fin 3, WeakD True i u (d i)) ∧
    (∀ i j : Fin 3, WeakD False j (d i) (dd i j)) ∧
    ∀ v : Velocity P, Solenoidal v →
      (∫ x, inner ℂ (v x) (g x) ∂P.μ) =
        ∫ x, inner ℂ (v x)
          ((ν : ℝ) • (∑ i : Fin 3, dd i i x) - (baseFlow x 2) • d 2 x +
            EuclideanSpace.single 2 (2 * Wfield x (u x))) ∂P.μ

/-- Strongly continuous semigroup `S_ν(t) = exp(t ℒ_ν)` on `ℋ`, characterized via integrated orbits. -/
def IsSemigroup (P : Pipe) (ν : ℝ) (S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P) : Prop :=
  S 0 = 1 ∧
  (∀ s t : ℝ≥0, S (s + t) = S s * S t) ∧
  (∀ u₀ : SolenoidalSpace P, Continuous (fun t : ℝ≥0 => S t u₀)) ∧
  (∀ (u₀ : SolenoidalSpace P) (t : ℝ≥0),
    Generator P ν (∫ s in (0 : ℝ)..(t : ℝ), (S s.toNNReal u₀).1) ((S t u₀).1 - u₀.1))

/-- Bounded resolvent `R = (s - ℒ_ν)⁻¹` on `ℋ`. -/
def IsResolvent (P : Pipe) (ν : ℝ) (s : ℂ) (R : SolenoidalSpace P →L[ℂ] SolenoidalSpace P) : Prop :=
  ∀ f u : SolenoidalSpace P, R f = u ↔ Generator P ν u.1 (s • u.1 - f.1)

/-- Global strong solution of the perturbed no-slip Navier--Stokes equations (1.1),
    continuous in `H¹₀ ∩ ℋ` and locally square-integrable in `H²`, projected onto `ℋ`. -/
def IsStrongNSSol (P : Pipe) (ν : ℝ) (u_in : Velocity P) (u : ℝ≥0 → Velocity P) : Prop :=
  u 0 = u_in ∧
  (∀ t : ℝ≥0, Solenoidal (u t) ∧ IsRealField P (u t) ∧ InH10 P (u t)) ∧
  Continuous u ∧
  (∀ i : Fin 3, Continuous (fun t : ℝ≥0 => weakD1 P (u t) i)) ∧
  (∀ T : ℝ, 0 < T →
    (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), InH2 P (u t.toNNReal)) ∧
    IntegrableOn (fun t : ℝ => normH2 P (u t.toNNReal) ^ 2) (Set.Icc (0 : ℝ) T)) ∧
  (∀ (t : ℝ≥0) (v : Velocity P), Solenoidal v →
    (∫ x, inner ℂ (v x) ((u t - u_in) x) ∂P.μ) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (∫ x, inner ℂ (v x)
          ((ν : ℝ) • (∑ i : Fin 3, weakD2 P (u s.toNNReal) i i x) -
            (baseFlow x 2) • weakD1 P (u s.toNNReal) 2 x +
            EuclideanSpace.single 2 (2 * Wfield x (u s.toNNReal x)) -
            ∑ i : Fin 3, (u s.toNNReal x i) • weakD1 P (u s.toNNReal) i x) ∂P.μ))

/-! ## 4. Unit Disk, Scaled & Limiting Disk Problems (5.1) & (6.2), and Chandler Objects -/

abbrev DiscPoint := Fin 2 → ℝ
def unitDisc : Set DiscPoint := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
def discMeasure : Measure DiscPoint := volume.restrict unitDisc
abbrev DiscScalar := Lp ℂ 2 discMeasure
abbrev DiscVector2 := Fin 2 → DiscScalar

/-- Weak derivative on the unit disk `𝔻` (`wall = True` enforces zero boundary trace). -/
def DiscD (wall : Prop) (i : Fin 2) (f g : DiscScalar) : Prop :=
  ∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (wall ∨ tsupport φ ⊆ unitDisc) →
    (∫ x, φ x * g x ∂discMeasure) = -(∫ x, fderiv ℝ φ x (Pi.single i 1) * f x ∂discMeasure)

/-- Canonical weak first derivative on `𝔻` (unique under `discD_unique`). -/
def discD1 (i : Fin 2) (f : DiscScalar) : DiscScalar :=
  if h : ∃ g : DiscScalar, DiscD True i f g then Classical.choose h else 0
/-- Concrete `L²(𝔻)²` norm of a 2D transverse vector field on the unit disk. -/
def discVecL2 (a : DiscVector2) : ℝ := Real.sqrt (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2)
/-- Concrete `H¹(𝔻)` gradient norm `‖∇_x w‖_{L²(𝔻)}`. -/
def discGradL2 (w : DiscScalar) : ℝ := Real.sqrt (‖discD1 0 w‖ ^ 2 + ‖discD1 1 w‖ ^ 2)
/-- Concrete `H¹(𝔻)²` gradient norm `‖∇_x a‖_{L²(𝔻)}`. -/
def discGradVecL2 (a : DiscVector2) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖discD1 i (a j)‖ ^ 2)
/-- Concrete `L²(𝔻)³` norm of a disk forcing pair `(F_⊥, F_z)`. -/
def discForcingL2 (Fperp : DiscVector2) (Fz : DiscScalar) : ℝ :=
  Real.sqrt (‖Fperp 0‖ ^ 2 + ‖Fperp 1‖ ^ 2 + ‖Fz‖ ^ 2)

/-- Weak solution of the scaled disk resolvent system (6.2) at `(ν, κ, σ)` with forcing `(Fperp, Fz)`. -/
def ScaledDiskSol (ν κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar)
    (Fperp : DiscVector2) (Fz : DiscScalar) : Prop :=
  (∃ da : Fin 2 → DiscVector2, ∀ i j : Fin 2, DiscD True i (a j) (da i j)) ∧
  (∃ dw : Fin 2 → DiscScalar, ∀ i : Fin 2, DiscD True i w (dw i)) ∧
  (∫ x, w x ∂discMeasure) = 0 ∧
  (∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ unitDisc →
    (∫ x, (fderiv ℝ φ x (Pi.single 0 1) * a 0 x + fderiv ℝ φ x (Pi.single 1 1) * a 1 x) ∂discMeasure) =
      ∫ x, φ x * (Complex.I * (κ : ℂ) * w x) ∂discMeasure) ∧
  (∀ (φ : Fin 2 → DiscPoint → ℂ),
    (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧ tsupport (φ j) ⊆ unitDisc) →
    ∀ da : Fin 2 → DiscVector2, (∀ i j, DiscD True i (a j) (da i j)) →
      (∑ j : Fin 2, ∫ x, φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
        (((ν * κ) ^ 2 : ℝ) : ℂ)) * a j x) ∂discMeasure) +
      (∑ j : Fin 2, ∑ i : Fin 2, ∫ x, fderiv ℝ (φ j) x (Pi.single i 1) * da i j x ∂discMeasure) -
      (∑ j : Fin 2, ∫ x, fderiv ℝ (φ j) x (Pi.single j 1) * π x ∂discMeasure) =
      ∑ j : Fin 2, ∫ x, φ j x * Fperp j x ∂discMeasure) ∧
  (∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ unitDisc →
    ∀ dw : Fin 2 → DiscScalar, (∀ i, DiscD True i w (dw i)) →
      (∫ x, φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ) +
        (((ν * κ) ^ 2 : ℝ) : ℂ)) * w x -
        2 * ((x 0 : ℂ) * a 0 x + (x 1 : ℂ) * a 1 x) +
        Complex.I * (((ν ^ 2 * κ : ℝ) : ℂ)) * π x) ∂discMeasure) +
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (Pi.single i 1) * dw i x ∂discMeasure) =
      ∫ x, φ x * Fz x ∂discMeasure)

/-- Weak solution of the limiting disk system (5.1) for `κ ≥ 0`, `σ ∈ iℝ`. -/
def LimitingDiskSol (κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (d0 : ℂ) : Prop :=
  (∃ da : Fin 2 → DiscVector2, ∀ i j : Fin 2, DiscD True i (a j) (da i j)) ∧
  (∃ dw : Fin 2 → DiscScalar, ∀ i : Fin 2, DiscD True i w (dw i)) ∧
  (∫ x, w x ∂discMeasure) = 0 ∧
  (∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ unitDisc →
    (∫ x, (fderiv ℝ φ x (Pi.single 0 1) * a 0 x + fderiv ℝ φ x (Pi.single 1 1) * a 1 x) ∂discMeasure) =
      ∫ x, φ x * (Complex.I * (κ : ℂ) * w x) ∂discMeasure) ∧
  (∀ (φ : Fin 2 → DiscPoint → ℂ),
    (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧ tsupport (φ j) ⊆ unitDisc) →
    ∀ da : Fin 2 → DiscVector2, (∀ i j, DiscD True i (a j) (da i j)) →
      (∑ j : Fin 2, ∫ x, φ j x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ)) * a j x) ∂discMeasure) +
      (∑ j : Fin 2, ∑ i : Fin 2, ∫ x, fderiv ℝ (φ j) x (Pi.single i 1) * da i j x ∂discMeasure) -
      (∑ j : Fin 2, ∫ x, fderiv ℝ (φ j) x (Pi.single j 1) * π x ∂discMeasure) = 0) ∧
  (∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ unitDisc →
    ∀ dw : Fin 2 → DiscScalar, (∀ i, DiscD True i w (dw i)) →
      (∫ x, φ x * ((σ + Complex.I * (κ : ℂ) * ((1 - x 0 ^ 2 - x 1 ^ 2 : ℝ) : ℂ)) * w x -
        2 * ((x 0 : ℂ) * a 0 x + (x 1 : ℂ) * a 1 x) - d0) ∂discMeasure) +
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (Pi.single i 1) * dw i x ∂discMeasure) = 0)

/-- Radial Bessel operator `D_n f(r) = f''(r) + r⁻¹ f'(r) - n² r⁻² f(r)`. -/
def besselD (n : ℕ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + deriv f r / (r : ℂ) - ((n : ℂ) ^ 2 / (r : ℂ) ^ 2) * f r

/-- Limiting angular-mode system (5.2) for `n ≥ 1`, `κ > 0`, `c ∈ ℝ`. -/
def LimitingRadialSystem (n : ℕ) (κ c : ℝ) (W Ω₁ Y : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ Ω₁ ∧ ContDiff ℝ ∞ Y ∧
  W 0 = 0 ∧ W 1 = 0 ∧ deriv W 1 = 0 ∧ Ω₁ 0 = 0 ∧ Y 0 = 0 ∧ Y 1 = 0 ∧
  (∃ r ∈ Set.Ioo (0 : ℝ) 1, W r ≠ 0) ∧
  ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    Ω₁ r = besselD n W r ∧
    Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Ω₁ r =
      besselD n (fun t => Ω₁ t + Y t) r - 4 * Complex.I * (κ : ℂ) * W r ∧
    Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Y r =
      besselD n Y r + 4 * Complex.I * (κ : ℂ) * W r

/-- Six-state vector `(Y, Ω₁, W, θY, θΩ₁, θW)`. -/
abbrev SixState := Fin 6 → ℂ

def waveN (n : ℕ) (l : ℝ) (x : ℂ) : ℂ := (n : ℂ) ^ 2 + (l : ℂ) ^ 2 * x
def waveV (κ c : ℝ) (x : ℂ) : ℂ := Complex.I * (κ : ℂ) * (1 - x - (c : ℂ))
def waveA (n : ℕ) (l : ℝ) (x : ℂ) : ℂ := 2 * (l : ℂ) ^ 2 / waveN n l x

/-- Chandler six-state ODE rows (eq. (5.3)). -/
def SixRows (n : ℕ) (l κ c : ℝ) (x Y Ω W Y₁ Ω₁ W₁ Y₂ Ω₂ W₂ : ℂ) : Prop :=
  let N := waveN n l x; let m := x * waveV κ c x; let M := N + m
  let a := x * waveA n l x; let γ := (n : ℂ) ^ 2 / N; let β := 2 * a * γ
  let b := 4 * Complex.I * (κ : ℂ) * x * γ
  Y₂ = M * Y - a * Y₁ + β * Ω - b * W ∧
  Ω₂ = (M - β) * Ω - m * Y + 2 * a * Y₁ + a * Ω₁ + 2 * b * W ∧
  W₂ = N * W + a * W₁ + x * Ω

/-- First-order six-state ODE at `x ∈ ℂ` (`v = dq/dx`). -/
def SixAt (n : ℕ) (l κ c : ℝ) (x : ℂ) (u v : SixState) : Prop :=
  2 * x * v 0 = u 3 ∧ 2 * x * v 1 = u 4 ∧ 2 * x * v 2 = u 5 ∧
  SixRows n l κ c x (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (2 * x * v 3) (2 * x * v 4) (2 * x * v 5)

structure ParameterBox where
  order : ℕ
  kmin : ℝ
  kmax : ℝ
  Lmin : ℝ
  Lmax : ℝ
  cmin : ℝ
  cmax : ℝ

def ParameterBox.contains (b : ParameterBox) (n : ℕ) (κ L c : ℝ) : Prop :=
  n = b.order ∧ κ ∈ Set.Icc b.kmin b.kmax ∧ L ∈ Set.Icc b.Lmin b.Lmax ∧ c ∈ Set.Icc b.cmin b.cmax
def matchPoint : ℂ := 1 / 2 + 3 * Complex.I / 16
def planeSolution (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) : Prop :=
  ∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v
/-- Principal complex square root (`z ^ (1/2 : ℂ)`). -/
def csqrt (z : ℂ) : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
def regularPlane (n : ℕ) (l κ c : ℝ) : Set SixState :=
  {v | ∃ q, planeSolution n l κ c q ∧ q matchPoint = v ∧
    ∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
      ∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → q x = (csqrt x) ^ n • F x}
def wallPlane (n : ℕ) (l κ c : ℝ) : Set SixState :=
  {v | ∃ q, planeSolution n l κ c q ∧ q matchPoint = v ∧ q 1 0 = 0 ∧ q 1 2 = 0 ∧ q 1 5 = 0}
def dissipation (α : ℝ) (n : ℤ) : ℝ := α ^ 2 + max (578 / 100) (((n.natAbs : ℝ) - 1) ^ 2)
def speedDistance (c : ℝ) : ℝ := max 0 (max (-c) (c - 1))

/-- Squared first positive zero `j_n²` of `J_n` (variational Dirichlet eigenvalue on `(0,1)`),
    with explicit integrability and axis vanishing (`1 ≤ n → f 0 = 0`) so Lean's totalized
    integral never produces a spurious zero quotient. -/
def dirichletSq (n : ℕ) : ℝ :=
  sInf {j : ℝ | ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ f 1 = 0 ∧ (1 ≤ n → f 0 = 0) ∧
    IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
    IntegrableOn (fun r => r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
    (0 < ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2) ∧
    j = (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖deriv f r‖ ^ 2 + ((n : ℝ) ^ 2 / r) * ‖f r‖ ^ 2) /
        (∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2)}

namespace Contour

def kSq (n : ℕ) (l : ℝ) : ℝ := (n : ℝ) ^ 2 + l ^ 2
def join (n : ℕ) (l : ℝ) : ℝ := if 3 ≤ kSq n l then 1 / 2 else 3 / 8
def eta (n : ℕ) (l : ℝ) : ℝ := if 3 ≤ kSq n l then 9 / 25 else 3 / 5
def tau (n : ℕ) (l : ℝ) : ℝ := if 3 ≤ kSq n l then 33 / 20 else 11 / 20
def path (n : ℕ) (l t : ℝ) : ℂ :=
  (t : ℂ) + Complex.I * ((min (eta n l * t) (9 / 25 * (1 - t)) : ℝ) : ℂ)
def mSq (n : ℕ) (l t : ℝ) : ℝ := (n : ℝ) ^ 2 + l ^ 2 * t
def weight (n : ℕ) (l t : ℝ) : ℝ := min 1 (mSq n l t / 49)
def lambda (κ c y : ℝ) : ℝ := y * Real.sqrt (κ * (y + |c|))

def negcoef : List ℝ := [
  6629703975455833 / 4503599627370496, 6020772269839069 / 4503599627370496, 7990466602865829 / 72057594037927936, -1533239234139217 / 1125899906842624,
  -308496574474879 / 9007199254740992, 8700233904139419 / 18014398509481984, -1714970738102685 / 9007199254740992, -5828063241783885 / 4503599627370496]

def poscoef : List ℝ := [
  3343753838336567 / 1125899906842624, 717344607646641 / 1125899906842624, 3747535321927537 / 9007199254740992, 8831046496855 / 1099511627776, 2028781560137861 / 4503599627370496, 5445527489435035 / 4503599627370496,
  5615470821373861 / 2251799813685248, 2272640220960905 / 1125899906842624, 8777425601752549 / 9007199254740992, 8217538096077849 / 9007199254740992, 7450079683577643 / 4503599627370496, 3533209015660975 / 4503599627370496,
  3730736895317445 / 4503599627370496, -7884541939630075 / 72057594037927936, -5507497020307653 / 4503599627370496, 3568021840780549 / 4503599627370496, -8658665679578789 / 4503599627370496, -2519403703543603 / 2251799813685248,
  8988464280291131 / 18014398509481984, -1133060630250143 / 2251799813685248, -4694822467548647 / 9007199254740992, -8494149185190945 / 144115188075855872, -6895911749429703 / 18014398509481984, -7665261673773405 / 4503599627370496,
  -2540165297825781 / 4503599627370496, 6681990767129605 / 4503599627370496, 1711435412395199 / 2251799813685248, -5786585089215803 / 36028797018963968, 2282671989130873 / 2251799813685248, 2905902623564539 / 4503599627370496,
  5112126009020797 / 36028797018963968, 8172412027811597 / 18014398509481984, 1122702351107191 / 4503599627370496, -2093813538757091 / 18014398509481984, -5428098558877111 / 72057594037927936, 5711735263408905 / 9007199254740992,
  2373757291594441 / 18014398509481984, -170084069427181 / 562949953421312, -6170922281415601 / 9007199254740992, 4891179411302001 / 9007199254740992, -5008047821632265 / 4503599627370496, -7185673349454721 / 9007199254740992,
  -5883322409211721 / 18014398509481984, -727646591794251 / 4503599627370496, 7835903063654473 / 36028797018963968, -512734817576131 / 4503599627370496, -5281911714972665 / 9007199254740992, -4023876195062991 / 2251799813685248]

def bern (m j : ℕ) (z : ℝ) : ℝ := (Nat.choose m j : ℝ) * z ^ j * (1 - z) ^ (m - j)
def correction (j : ℕ) (c y z : ℝ) : ℝ :=
  let r : ℕ := if 0 ≤ c then 3 else 0; let s : ℕ := if 0 ≤ c then 3 else 2
  let data := if 0 ≤ c then poscoef else negcoef
  ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range s,
    (data[((j * (r + 1) + a) * s + b)]?.getD 0) * bern r a (y ^ 2 / (y ^ 2 + c ^ 2)) * bern s (b + 1) z
def evaluate (κ f D p : ℝ) (o : ℂ) (e : ℝ) (ρ R C μ : ℂ) (u : SixState) : ℝ :=
  let S := -R * (2 - ρ); let A := u 0 - R * u 2; let B := u 1 - S * u 2
  let A₁ := u 3 - R * u 5; let B₁ := u 4 - S * u 5
  let z := (u 2 - C * (B + ρ * A)) * (Real.sqrt κ : ℂ); let w := (u 5 - C * (B₁ + ρ * A₁)) * (Real.sqrt κ : ℂ)
  let f₀ := A + A₁ * μ; let f₂ := A - A₁ * μ
  let f₁ := B + B₁ * μ - ρ * f₂ / 4; let f₃ := B - B₁ * μ - ρ * f₀ / 4
  D * (16 * ‖f₀‖ ^ 2 + ‖f₁‖ ^ 2 - (1 + 9 * f) * (16 * ‖f₂‖ ^ 2 + ‖f₃‖ ^ 2)) +
    (p * ‖z‖ ^ 2 + 2 * (conj z * o * w).re + e * ‖w‖ ^ 2)
def form (n : ℕ) (l κ c t Dsq p : ℝ) (o : ℂ) (e : ℝ) (u : SixState) : ℝ :=
  let x := path n l t; let N := waveN n l x; let m := x * waveV κ c x; let M := N + m
  let b := 4 * Complex.I * (κ : ℂ) * x * ((n : ℂ) ^ 2 / N)
  evaluate κ (weight n l t) (100 / Dsq) p o e (m / M) (b / M) (x / M) (csqrt M)⁻¹ u
def off (n : ℕ) (l t τ : ℝ) : ℂ :=
  let N := waveN n l (path n l t)
  13 / 10 * ((csqrt N)⁻¹ + Complex.I * ((τ * (1 - weight n l t) : ℝ) : ℂ) / ((Real.sqrt (mSq n l t) : ℂ) * N))
def diag (n : ℕ) (l t : ℝ) : ℝ := -3 / 4 * weight n l t / ‖waveN n l (path n l t)‖
def first (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) (t : ℝ) : ℝ :=
  form n l κ c t (64 * mSq n l t) (-3 / 4 * weight n l t) (off n l t (tau n l)) (diag n l t) (q (path n l t))

def second (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) (t : ℝ) : ℝ :=
  let j := join n l; let y := 1 - t; let y₀ := 1 - j
  let v := (lambda κ c y)⁻¹; let dv := v - (lambda κ c y₀)⁻¹; let K := kSq n l
  let Dsq := mSq n l t * ((y + |c|) / (y₀ + |c|)) * (2 / 5 + 38 / 5 * (Real.sqrt (y / y₀)) ^ 3) ^ 2
  let Q := form n l κ c t Dsq; let u := q (path n l t)
  if 3 ≤ K then
    Q (-3 / 4 * weight n l t + 13 / 2 * (1 / y - 2) / K -
        (if 10000 ≤ K then 4 * (1 - 2 * y) * (1 / 128 - v) else 0))
      (off n l t (33 / 10 * y))
      (diag n l t * (7 / 20 + 13 / 10 * y) + 3 / 4 * dv / K) u
  else
    let z := 1 - y / y₀; let C := fun i => correction i c y z
    Q ((-3 / 4 * y₀ * weight n l j + C 0 / K) / y)
      (off n l j (tau n l) + ((C 1 : ℂ) + Complex.I * (C 2 : ℂ)) / (K : ℂ))
      (diag n l j + (-3 / 200 * z + y / Real.sqrt K * C 3 + 3 / 4 * dv) / K) u

end Contour

/-! ## 5. Radial Norms, Modal Data, and Unweighted Strong Space -/

def radL2Sq (f : ℝ → ℂ) : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖f r‖ ^ 2
def radL2 (f : ℝ → ℂ) : ℝ := Real.sqrt (radL2Sq f)

def radEm (n : ℕ) (l : ℝ) (w : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ r in Set.Ioo (0 : ℝ) 1,
    r * ‖deriv w r‖ ^ 2 + ((n : ℝ) ^ 2 / r + l ^ 2 * r) * ‖w r‖ ^ 2)

/-- Mode-level `L²_t` norms of a forced weighted linear solution on fiber `(n, ℓ)` and its
    transported Stokes comparison `p` (Sec. 2--3). -/
structure ModalData where
  supU : ℝ
  gradL2 : ℝ
  uL2 : ℝ
  wL2 : ℝ
  uzL2 : ℝ
  uIn : ℝ
  gL2 : ℝ
  supP : ℝ
  gradPL2 : ℝ
  pL2 : ℝ
  wPL2 : ℝ
  pzL2 : ℝ
  wVL2 : ℝ
  vzL2 : ℝ
  supU_nn : 0 ≤ supU
  gradL2_nn : 0 ≤ gradL2
  uL2_nn : 0 ≤ uL2
  wL2_nn : 0 ≤ wL2
  uzL2_nn : 0 ≤ uzL2
  uIn_nn : 0 ≤ uIn
  gL2_nn : 0 ≤ gL2
  supP_nn : 0 ≤ supP
  gradPL2_nn : 0 ≤ gradPL2
  pL2_nn : 0 ≤ pL2
  wPL2_nn : 0 ≤ wPL2
  pzL2_nn : 0 ≤ pzL2
  wVL2_nn : 0 ≤ wVL2
  vzL2_nn : 0 ≤ vzL2

/-- Unweighted strong evolution space `C_b([0,∞); H¹₀ ∩ ℋ) ∩ L²_t H²` for Section 8 (no `ν`-weights). -/
structure StrongSpace (P : Pipe) where
  Carrier : Type
  instNormed : NormedAddCommGroup Carrier
  instModule : NormedSpace ℝ Carrier
  instComplete : CompleteSpace Carrier
  eval : Carrier → ℝ≥0 → Velocity P
  eval_mem : ∀ u t, Solenoidal (eval u t) ∧ InH10 P (eval u t)
  eval_H2 : ∀ u, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), InH2 P (eval u t.toNNReal)
  supL2 : Carrier → ℝ
  L2H1 : Carrier → ℝ
  supH1 : Carrier → ℝ
  L2H2 : Carrier → ℝ
  L2W : Carrier → ℝ
  supL2_nn : ∀ u, 0 ≤ supL2 u
  L2H1_nn : ∀ u, 0 ≤ L2H1 u
  supH1_nn : ∀ u, 0 ≤ supH1 u
  L2H2_nn : ∀ u, 0 ≤ L2H2 u
  L2W_nn : ∀ u, 0 ≤ L2W u
  norm_eq : ∀ u, ‖u‖ = supL2 u + L2H1 u + supH1 u + L2H2 u
  supL2_tri : ∀ u v, supL2 (u + v) ≤ supL2 u + supL2 v
  L2H1_tri : ∀ u v, L2H1 (u + v) ≤ L2H1 u + L2H1 v
  supH1_tri : ∀ u v, supH1 (u + v) ≤ supH1 u + supH1 v
  L2H2_tri : ∀ u v, L2H2 (u + v) ≤ L2H2 u + L2H2 v
  supL2_neg : ∀ u, supL2 (-u) = supL2 u
  L2H1_neg : ∀ u, L2H1 (-u) = L2H1 u
  supH1_neg : ∀ u, supH1 (-u) = supH1 u
  L2H2_neg : ∀ u, L2H2 (-u) = L2H2 u
  eval_bounds : ∀ (u : Carrier) (γ ν : ℝ), 0 < γ → 0 < ν →
    let u_phys : ℝ≥0 → Velocity P := fun t => (Real.exp (-(γ * ν * (t : ℝ))) : ℂ) • eval u t
    BddAbove (Set.range fun t : ℝ≥0 =>
      Real.exp (γ * ν * (t : ℝ)) * (ν * ‖u_phys t‖ + ν ^ (5 / 3 : ℝ) * normH1 P (u_phys t))) ∧
    IntegrableOn (fun t : ℝ =>
      (Real.exp (γ * ν * t) * normH2 P (u_phys t.toNNReal)) ^ 2) (Set.Ioi 0) ∧
    (⨆ t : ℝ≥0, Real.exp (γ * ν * (t : ℝ)) *
      (ν * ‖u_phys t‖ + ν ^ (5 / 3 : ℝ) * normH1 P (u_phys t))) ≤
      ν * supL2 u + ν ^ (5 / 3 : ℝ) * supH1 u ∧
    Real.sqrt (∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (γ * ν * t) * normH2 P (u_phys t.toNNReal)) ^ 2) ≤ L2H2 u

attribute [instance] StrongSpace.instNormed StrongSpace.instModule StrongSpace.instComplete

/-! ## 6. Explicit Theorem-Parameter Input Structures -/

/-- **Chandler (Zenodo 25445398, Dec 18, 2026)** external inputs: Theorem 1.1 (`linearStability`),
    §3 scalar exclusion specialized to `l = 0` (`zeroNonzero`, from `ZeroExclusion.lean`),
    Computations 6.1--6.2 (`hboxes`), 7.1 (`hstart`), 7.3 (`hwall`), and integrated contour
    monotonicity (`hderiv`, from `ContourSeparation.lean`). -/
structure ChandlerInputs where
  linearStability :
    ∀ ν : ℝ, 0 < ν →
      ∃ M C : ℝ, M < 0 ∧ 1 ≤ C ∧
        ∀ P : Pipe, ∃ S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P,
          IsSemigroup P ν S ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ C * Real.exp (M * (t : ℝ) / 2)
  zeroNonzero :
    ∀ (κ c : ℝ) (Q : ℝ → ℂ),
      0 < κ → ContDiff ℝ ∞ Q →
      (∃ r ∈ Set.Ioo (0 : ℝ) 1, Q r ≠ 0) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv Q) r + deriv Q r / (r : ℂ) - (1 / (r : ℂ) ^ 2) * Q r =
          Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Q r) →
      (∫ r in Set.Ioo (0 : ℝ) 1, Q r * ((r ^ 2 : ℝ) : ℂ)) ≠ 0
  hboxes :
    ∃ boxes : Fin 37554 → ParameterBox,
      (∀ (n : ℕ) (l κ c w u A : ℝ),
        1 ≤ n → n ≤ 35 → 0 < l →
        5764607523034235 / 576460752303423488 ≤ κ → κ ≤ 10000 →
        81 * l < κ → l ^ 3 ≤ κ → l * dissipation l n ≤ κ →
        (n : ℝ) ≤ w → 0 ≤ u → A = 4 * κ + 4 * l ^ 2 * w / n →
        (n : ℝ) * w ^ 2 ≤ κ + u * w → (dirichletSq n + l ^ 2) * u ≤ A →
        (n : ℝ) ^ 2 * dirichletSq n ≤ ((n : ℝ) ^ 2 + l ^ 2) * w ^ 2 →
        -2 / (n : ℝ) ^ 2 - u * w / (n * κ) ≤ c →
        c ≤ 1 + (if n = 1 then (1 / 16 : ℝ) else 0) + u * w / (n * κ) →
        (0 < speedDistance c → κ * speedDistance c * u ≤ A + (l / n) * Real.sqrt (A * u)) →
        ∃ i : Fin 37554, (boxes i).contains n κ (l ^ 2) c) ∧
      (∀ (i : Fin 37554) (n : ℕ) (l κ c : ℝ), 0 ≤ l →
        (boxes i).contains n κ (l ^ 2) c →
        ∀ v ∈ regularPlane n l κ c ∩ wallPlane n l κ c, v = 0)
  hstart :
    ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → n ≤ 6 → 0 < κ →
      ∀ a ∈ Set.Ioo 0 (Contour.join n l),
        l ^ 2 * a ∈ Set.Icc 0 (49 - (n : ℝ) ^ 2) →
        Real.sqrt κ * a ∈ Set.Icc (0 : ℝ) 28 → |κ * (1 - c) * a| ≤ 784 →
        ((3 ≤ Contour.kSq n l ∧
          (l ^ 2 * a = 49 - (n : ℝ) ^ 2 ∨ Real.sqrt κ * a = 28 ∨ |κ * (1 - c) * a| = 784)) ∨
         (Contour.kSq n l < 3 ∧ n = 1 ∧ l ^ 2 * a ≤ 3 / 4 ∧
          (Real.sqrt κ * a = 28 ∨ |κ * (1 - c) * a| = 784))) →
        ∀ q : ℂ → SixState, planeSolution n l κ c q →
          (∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
            ∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → q x = (csqrt x) ^ n • F x) →
          q (Contour.path n l a) ≠ 0 → 0 < Contour.first n l κ c q a
  hderiv :
    ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (Contour.kSq n l)) ^ 3 < (189 / 100 : ℝ) ^ 3 * κ → |c| ≤ 3 →
      ∀ q : ℂ → SixState,
        (∀ x : ℂ, 0 < x.re → q x ≠ 0 ∧ ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) →
        (∀ a t : ℝ, 0 ≤ a → a ≤ t → t ≤ Contour.join n l →
          (49 ≤ Contour.mSq n l a ∨ 28 ≤ Real.sqrt κ * a ∨ 784 ≤ |κ * (1 - c) * a|) →
          (a = 0 → ContinuousWithinAt q {x : ℂ | 0 < x.re} 0 ∧ q 0 = 0) →
          (a = 0 → 0 ≤ Contour.first n l κ c q t) ∧
          (0 < a → Contour.first n l κ c q a ≤ Contour.first n l κ c q t)) ∧
        (∀ y : ℝ, y ∈ Set.Ioc 0 (1 - Contour.join n l) → Contour.lambda κ c y ≤ 128 →
          (∀ s ∈ Set.Icc 0 (1 - Contour.join n l), Contour.lambda κ c s ≤ 128 → s ≤ y) →
          Contour.second n l κ c q (Contour.join n l) ≤ Contour.second n l κ c q (1 - y))
  hwall :
    ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (Contour.kSq n l)) ^ 3 < (189 / 100 : ℝ) ^ 3 * κ → |c| ≤ 3 →
      ∀ y ∈ Set.Ioc 0 (1 - Contour.join n l), Contour.lambda κ c y ≤ 128 →
        (y = 1 - Contour.join n l ∨ Contour.lambda κ c y = 128) →
        35 < Contour.lambda κ c y → (Contour.kSq n l < 3 → 49 < Contour.lambda κ c y) →
        Real.sqrt (Contour.kSq n l) * y < 49 →
        ∀ q : ℂ → SixState, planeSolution n l κ c q →
          q 1 0 = 0 → q 1 2 = 0 → q 1 5 = 0 → q (Contour.path n l (1 - y)) ≠ 0 →
          Contour.second n l κ c q (1 - y) < 0

/-- **Eight positive constants (`K0 ≥ 1`)** only; contains no estimates. Radial inequality
    hypotheses reside in `AxisymRadialSystem` and `NonAxisymRadialSystem` and enter `theorem_1_1`
    exclusively through `StandardPDEInputs.modal_to_semigroup` (motivated by Chen--Wei--Zhang,
    CPAM 2023, and Goel v2, Zenodo 25664026). -/
structure CWZGoelInputs where
  cStar : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  K0 : ℝ
  nu0 : ℝ
  C_cwz : ℝ
  c_exp : ℝ
  cStar_pos : 0 < cStar
  C1_pos : 0 < C1
  C2_pos : 0 < C2
  C3_pos : 0 < C3
  K0_ge : 1 ≤ K0
  nu0_pos : 0 < nu0
  C_cwz_pos : 0 < C_cwz
  c_exp_pos : 0 < c_exp

/-- Predicate asserting `(vr, vz)` satisfies the CWZ/Goel axisymmetric radial bounds (3.7)--(3.8). -/
def AxisymRadialSystem (hCWZ : CWZGoelInputs) (ν l γ τ S_val vr vz : ℝ) : Prop :=
  let q := l / ν; let lam : ℂ := (1 + τ / l : ℝ) + Complex.I * (γ / q : ℝ)
  ∃ (Om_a Om_b Ra1 Rb1 Om1 : ℝ),
    0 ≤ Om_a ∧ 0 ≤ Om_b ∧ 0 ≤ Ra1 ∧ 0 < Rb1 ∧ 0 ≤ Om1 ∧ 0 ≤ vr ∧ 0 ≤ vz ∧
    Om1 ≤ Om_a + (Ra1 / Rb1) * Om_b ∧
    Om_a ≤ hCWZ.C_cwz * ν⁻¹ * q ^ (-(1 / 2 : ℝ)) * S_val ∧
    Ra1 ≤ hCWZ.C_cwz * ν⁻¹ * q ^ (-(5 / 6 : ℝ)) * S_val ∧
    Om_b / Rb1 ≤ hCWZ.C_cwz * ((q * ‖lam‖) ^ (1 / 4 : ℝ) + q ^ (1 / 3 : ℝ) + 1 + Real.sqrt l) ∧
    (2 < ‖lam‖ → (∀ r ∈ Set.Icc (0 : ℝ) 1, ‖lam‖ / 4 ≤ |lam.re - r ^ 2|) →
      Om_a ≤ hCWZ.C_cwz * S_val / (ν * q * ‖lam‖) ∧ Ra1 ≤ hCWZ.C_cwz * S_val / (ν * q * ‖lam‖)) ∧
    vr ≤ (1 + l ^ 2)⁻¹ * Om1 ∧ vz ≤ l⁻¹ * (1 + l ^ 2) ^ (-(1 / 2 : ℝ)) * Om1

/-- Predicate asserting `(W_L2, vz_L2)` satisfies the CWZ/Goel non-axisymmetric radial system
    (3.3)--(3.4), (4.1)--(4.3) with common wall profile `(Wa, Ua, Ua)` and UN-CANCELLED axial
    recovery identity (3.4) `2 i ℓ v_z = U - W_1 - a W'` (cancellation `Ua - Ua = 0` is proved
    in `ShortWaveNonAxisym`). -/
def NonAxisymRadialSystem (hCWZ : CWZGoelInputs) (n : ℕ) (ν l γ τ S_val W_L2 vz_L2 : ℝ) : Prop :=
  let q := l / ν; let m := (n : ℝ) + l
  let lam : ℂ := (1 + τ / l : ℝ) + Complex.I * (γ / q : ℝ)
  let Zstar := ((n : ℝ) * q) ^ (1 / 2 : ℝ) + (q ^ 2 * ‖lam‖) ^ (1 / 3 : ℝ)
  let A := (q * ‖lam - 1‖) ^ (1 / 2 : ℝ) + q ^ (1 / 3 : ℝ) + m
  let aCoeff : ℝ → ℂ := fun r => 2 * (r : ℂ) * (l : ℂ) ^ 2 / ((n : ℂ) ^ 2 + (r : ℂ) ^ 2 * (l : ℂ) ^ 2)
  ∃ (normArt normErr beta Se : ℝ) (W W_rem W1 W1_rem U U_rem vz Wa Ua : ℝ → ℂ) (W_art_L2 aW_art_L2 : ℝ),
    0 ≤ normArt ∧ 0 ≤ normErr ∧ 0 ≤ beta ∧ 0 ≤ Se ∧ 0 ≤ W_art_L2 ∧ 0 ≤ aW_art_L2 ∧
    0 ≤ W_L2 ∧ 0 ≤ vz_L2 ∧
    normArt ≤ hCWZ.C_cwz * S_val / (ν * Zstar) ∧
    beta ≤ hCWZ.C_cwz * A * m ^ (5 / 4 : ℝ) * S_val / (ν * (n : ℝ) * q ^ (1 / 4 : ℝ) * Zstar ^ (3 / 4 : ℝ)) ∧
    Se ≤ hCWZ.C_cwz * (ν * l ^ 2 * (n : ℝ) ^ 2 * m ^ (-4 : ℝ) * A ^ (-(1 / 2 : ℝ)) +
                       (n : ℝ) ^ 2 * l * m ^ (-(5 / 2 : ℝ)) * A ^ (-2 : ℝ)) ∧
    normErr ≤ hCWZ.C_cwz * Se / (ν * Zstar) ∧
    ContDiff ℝ ∞ W_rem ∧ ContDiff ℝ ∞ Wa ∧ ContDiff ℝ ∞ Ua ∧ Wa 1 = 0 ∧
    (∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      ∫ r in Set.Ioo (0 : ℝ) ρ, r * ‖Ua r‖ ^ 2 ≤ hCWZ.C_cwz * A⁻¹ * Real.exp (-hCWZ.c_exp * (1 - ρ) * A)) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv Wa) r + (1 / (r : ℂ) - aCoeff r) * deriv Wa r -
        (((n : ℂ) ^ 2 / (r : ℂ) ^ 2 + (l : ℂ) ^ 2) * Wa r) = Ua r) ∧
    (∀ r, W r = W_rem r + (beta : ℂ) * Wa r) ∧
    (∀ r, W1 r = W1_rem r + (beta : ℂ) * Ua r) ∧
    (∀ r, U r = U_rem r + (beta : ℂ) * Ua r) ∧
    radL2 W_rem ≤ W_art_L2 ∧
    radL2 (fun r => aCoeff r * deriv W_rem r) ≤ aW_art_L2 ∧
    radL2 (fun r => U_rem r - W1_rem r) ≤ normArt + beta * normErr ∧
    W_art_L2 ≤ hCWZ.C_cwz * m ^ (-2 : ℝ) * (normArt + beta * normErr) ∧
    aW_art_L2 ≤ hCWZ.C_cwz * (l / (n : ℝ)) * m⁻¹ * (normArt + beta * normErr) ∧
    W_L2 = radL2 W ∧ vz_L2 = radL2 vz ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      2 * Complex.I * (l : ℂ) * vz r = U r - W1 r - aCoeff r * deriv W r) ∧
    IntegrableOn (fun r => r * ‖W_rem r‖ ^ 2) (Set.Ioo 0 1) ∧
    IntegrableOn (fun r => r * ‖Wa r‖ ^ 2) (Set.Ioo 0 1) ∧
    IntegrableOn (fun r => r * ‖U_rem r - W1_rem r‖ ^ 2) (Set.Ioo 0 1) ∧
    IntegrableOn (fun r => r * ‖aCoeff r * deriv W_rem r‖ ^ 2) (Set.Ioo 0 1) ∧
    IntegrableOn (fun r => r * ‖aCoeff r * deriv Wa r‖ ^ 2) (Set.Ioo 0 1) ∧
    IntegrableOn (fun r => r * ‖vz r‖ ^ 2) (Set.Ioo 0 1)

/-- **Linear PDE, Functional-Analysis, and Reduction Inputs** parameterized by a fixed
    `hCWZ : CWZGoelInputs` (no universal quantification over arbitrary small constants). -/
structure StandardPDEInputs (hCWZ : CWZGoelInputs) where
  weakD_unique :
    ∀ {P : Pipe} {wall : Prop} {i : Fin 3} {u v₁ v₂ : Velocity P},
      WeakD wall i u v₁ → WeakD wall i u v₂ → v₁ = v₂
  discD_unique :
    ∀ {wall : Prop} {i : Fin 2} {f g₁ g₂ : DiscScalar},
      DiscD wall i f g₁ → DiscD wall i f g₂ → g₁ = g₂
  lambda1 : ℝ
  lambda1_pos : 0 < lambda1
  transverse_poincare :
    ∀ (P : Pipe) (u : Velocity P), InH10 P u → lambda1 * ‖u‖ ^ 2 ≤ normGrad P u ^ 2
  stokes_form_bound :
    ∀ (P : Pipe) (v g : Velocity P), StokesGraph P v g → normGrad P v ^ 2 ≤ ‖v‖ * ‖g‖
  /-- Bogovskii-tested unrotated complex energy identity on any concrete `ScaledDiskSol` (6.2)
      with error bounds; the `π/4` rotation and eq. (6.3) are proved in `LongWave`. -/
  C_bog : ℝ
  C_bog_pos : 0 < C_bog
  bogovskii_tested_identity :
    ∀ (ν κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (Fperp : DiscVector2) (Fz : DiscScalar),
      0 < ν → ν ≤ 1 → 0 < κ →
      ScaledDiskSol ν κ σ a w π Fperp Fz →
      ∀ M : ℝ, 1 ≤ M → M * ν ^ 2 ≤ 1 →
        ∃ zMass zDiff zRest zForce : ℂ,
          σ * ((discVecL2 a ^ 2 + M * ‖w‖ ^ 2 : ℝ) : ℂ) +
            ((discGradVecL2 a ^ 2 + M * discGradL2 w ^ 2 : ℝ) : ℂ) +
            zMass + zDiff + zRest = zForce ∧
          ‖zMass‖ ≤ C_bog * κ * ‖σ‖ * discVecL2 a * ‖w‖ ∧
          ‖zDiff‖ ≤ C_bog * κ * discGradVecL2 a * ‖w‖ ∧
          ‖zRest‖ ≤ C_bog * (1 + κ ^ 2 + M) * (discVecL2 a ^ 2 + M * ‖w‖ ^ 2) ∧
          ‖zForce‖ ≤ C_bog * (1 + κ + M) * discForcingL2 Fperp Fz *
            Real.sqrt (discVecL2 a ^ 2 + M * ‖w‖ ^ 2)
  /-- Compactness passage from a normalized sequence of solutions of (6.2) with forcing tending
      to zero to a nonzero solution of the limiting disk system (5.1). -/
  disk_compactness :
    ∀ (K M : ℝ), 0 < K → 1 ≤ M →
      ∀ (νs κs : ℕ → ℝ) (σs : ℕ → ℂ)
        (as : ℕ → DiscVector2) (ws πs : ℕ → DiscScalar)
        (Fperps : ℕ → DiscVector2) (Fzs : ℕ → DiscScalar),
        (∀ j, ScaledDiskSol (νs j) (κs j) (σs j) (as j) (ws j) (πs j) (Fperps j) (Fzs j)) →
        Tendsto νs atTop (𝓝 0) →
        (∀ j, 0 < νs j) → (∀ j, 0 < κs j ∧ κs j ≤ K) →
        Tendsto (fun j => (σs j).re) atTop (𝓝 0) →
        (∃ R : ℝ, ∀ j, ‖σs j‖ ≤ R) →
        (∀ j, discVecL2 (as j) ^ 2 + M * ‖ws j‖ ^ 2 = 1) →
        Tendsto (fun j => discForcingL2 (Fperps j) (Fzs j)) atTop (𝓝 0) →
        (∃ C : ℝ, ∀ j, discGradVecL2 (as j) ^ 2 + M * discGradL2 (ws j) ^ 2 ≤ C) →
        ∃ (κ_lim : ℝ) (σ_lim : ℂ) (a : DiscVector2) (w π : DiscScalar) (d0 : ℂ),
          0 ≤ κ_lim ∧ σ_lim.re = 0 ∧ LimitingDiskSol κ_lim σ_lim a w π d0 ∧ (a ≠ 0 ∨ w ≠ 0)
  /-- Zero-product exclusion (`κ = 0`) for `LimitingDiskSol` (Lemma 5.1 at `κ = 0`). -/
  disc_zero_kappa_inj :
    ∀ (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (d0 : ℂ),
      σ.re = 0 → LimitingDiskSol 0 σ a w π d0 → a = 0 ∧ w = 0
  /-- Reduction of a nonzero solution of `LimitingDiskSol` at `κ > 0` (`σ = -i κ c`) to either
      the `n = 0` scalar ODE with zero moment or the `n ≥ 1` radial system (5.2).
      Parameter bounds (5.5)--(5.6) are proved in `LimitingFace`. -/
  limiting_disk_angular_mode :
    ∀ (κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (d0 : ℂ),
      0 < κ → σ.re = 0 → LimitingDiskSol κ σ a w π d0 → (a ≠ 0 ∨ w ≠ 0) →
      let c := -(σ.im / κ)
      (∃ Q : ℝ → ℂ, ContDiff ℝ ∞ Q ∧ (∃ r ∈ Set.Ioo (0 : ℝ) 1, Q r ≠ 0) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1,
          deriv (deriv Q) r + deriv Q r / (r : ℂ) - (1 / (r : ℂ) ^ 2) * Q r =
            Complex.I * (κ : ℂ) * ((1 - r ^ 2 - c : ℝ) : ℂ) * Q r) ∧
        (∫ r in Set.Ioo (0 : ℝ) 1, Q r * ((r ^ 2 : ℝ) : ℂ)) = 0) ∨
      (∃ (n : ℕ) (W Ω₁ Y : ℝ → ℂ), 1 ≤ n ∧ LimitingRadialSystem n κ c W Ω₁ Y)
  /-- Frobenius regular germ (5.4), common nonzero trace at `matchPoint`, and convergent
      `l → 0⁺` regular and wall continuations of the six-state ODE (5.3). -/
  frobenius_ode_continuation :
    ∀ (n : ℕ) (κ c : ℝ) (W Ω₁ Y : ℝ → ℂ),
      1 ≤ n → 0 < κ → LimitingRadialSystem n κ c W Ω₁ Y →
      ∃ (q₀ : ℂ → SixState) (v₀ : Fin 3 → ℂ) (F₀ : ℂ → SixState),
        v₀ ≠ 0 ∧
        q₀ matchPoint ∈ regularPlane n 0 κ c ∩ wallPlane n 0 κ c ∧
        q₀ matchPoint ≠ 0 ∧
        q₀ 0 = 0 ∧ ContinuousWithinAt q₀ {x : ℂ | 0 < x.re} 0 ∧
        AnalyticOnNhd ℂ q₀ {x : ℂ | 0 < x.re} ∧
        (∀ x : ℂ, 0 < x.re → q₀ x ≠ 0 ∧ ∃ v, HasDerivAt q₀ v x ∧ SixAt n 0 κ c x (q₀ x) v) ∧
        q₀ 1 0 = 0 ∧ q₀ 1 2 = 0 ∧ q₀ 1 5 = 0 ∧
        AnalyticAt ℂ F₀ 0 ∧
        F₀ 0 = ![v₀ 0, v₀ 1, v₀ 2, (n : ℂ) * v₀ 0, (n : ℂ) * v₀ 1, (n : ℂ) * v₀ 2] ∧
        (∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → q₀ x = (csqrt x) ^ n • F₀ x) ∧
        ∃ l0 : ℝ, 0 < l0 ∧
          ∃ (qreg qwall : ℝ → ℂ → SixState),
            (∀ l ∈ Set.Ioo 0 l0,
              (∀ x : ℂ, 0 < x.re → qreg l x ≠ 0 ∧ ∃ v, HasDerivAt (qreg l) v x ∧ SixAt n l κ c x (qreg l x) v) ∧
              qreg l 0 = 0 ∧ ContinuousWithinAt (qreg l) {x : ℂ | 0 < x.re} 0 ∧
              (∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
                ∀ᶠ (x : ℂ) in 𝓝 (0 : ℂ), 0 < x.re → qreg l x = (csqrt x) ^ n • F x)) ∧
            (∀ l ∈ Set.Ioo 0 l0,
              planeSolution n l κ c (qwall l) ∧
              qwall l 1 0 = 0 ∧ qwall l 1 2 = 0 ∧ qwall l 1 5 = 0 ∧
              (∀ x : ℂ, 0 < x.re → qwall l x ≠ 0)) ∧
            (∀ t ∈ Set.Ioc 0 (Contour.join n 0),
              Tendsto (fun l : ℝ => qreg l (Contour.path n l t)) (𝓝[>] 0)
                (𝓝 (q₀ (Contour.path n 0 t)))) ∧
            (∀ t ∈ Set.Icc (Contour.join n 0) 1,
              Tendsto (fun l : ℝ => qreg l (Contour.path n l t)) (𝓝[>] 0)
                (𝓝 (q₀ (Contour.path n 0 t))) ∧
              Tendsto (fun l : ℝ => qwall l (Contour.path n l t)) (𝓝[>] 0)
                (𝓝 (q₀ (Contour.path n 0 t))))
  /-- Modal-to-semigroup synthesis for the fixed `hCWZ` (separate supremum and dissipation energy
      inequalities; Laplace tail truncation is proved in `Sharpness`). -/
  C_source : ℝ
  C_source_pos : 0 < C_source
  modal_to_semigroup :
    ∀ (P : Pipe) (ν γ K δ C_long C_mod : ℝ),
      0 < ν → 0 < γ → 0 < K → 0 < δ → 0 < C_long → 0 < C_mod →
      (∃ M C : ℝ, M < 0 ∧ 1 ≤ C ∧
        ∃ S0 : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P,
          IsSemigroup P ν S0 ∧ ∀ t : ℝ≥0, ‖S0 t‖ ≤ C * Real.exp (M * (t : ℝ) / 2)) →
      (∀ (κ : ℝ) (σ : ℂ) (a : DiscVector2) (w π : DiscScalar) (Fperp : DiscVector2) (Fz : DiscScalar),
        0 < κ → κ ≤ K → |σ.re| ≤ δ →
        ScaledDiskSol ν κ σ a w π Fperp Fz →
        (1 + ‖σ‖) * (discVecL2 a + ‖w‖) ≤ C_long * discForcingL2 Fperp Fz) →
      (∀ (n : ℕ) (l : ℝ), 0 ≤ l →
        ∀ (m : ModalData),
          ((1 / 2 : ℝ) * m.supU ^ 2 ≤
            (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2) →
          (ν * m.gradL2 ^ 2 ≤
            (1 / 2 : ℝ) * m.uIn ^ 2 + γ * ν * m.uL2 ^ 2 + 2 * m.wL2 * m.uzL2 + m.gL2 * m.uL2) →
          (lambda1 * m.uL2 ^ 2 ≤ m.gradL2 ^ 2) →
          ((((if 1 ≤ n then (n : ℝ) - 1 else 0) ^ 2 + l ^ 2) * m.uL2 ^ 2 ≤ m.gradL2 ^ 2)) →
          (m.wL2 ≤ m.uL2 ∧ m.uzL2 ≤ m.uL2) →
          (m.supP + Real.sqrt ν * m.gradPL2 ≤ C_source * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2)) →
          (m.wPL2 ≤ m.pL2 ∧ m.pzL2 ≤ m.pL2 ∧ lambda1 * m.pL2 ^ 2 ≤ m.gradPL2 ^ 2) →
          (m.wL2 ≤ m.wPL2 + m.wVL2 ∧ m.uzL2 ≤ m.pzL2 + m.vzL2) →
          (l = 0 →
            m.wL2 ≤ C_source * ν ^ (-(1 / 2 : ℝ)) * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2) ∧
            m.uzL2 ≤ C_source * ν ^ (-(3 / 2 : ℝ)) * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2)) →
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
              m.wVL2 ≤ M_w * (C_source * l * m.gradPL2) ∧
              m.vzL2 ≤ M_z * (C_source * l * m.gradPL2)) →
          (0 < l → l ≤ K * ν → γ ≤ δ / 2 →
            m.wL2 + ν * m.uzL2 ≤
              C_long * (Real.sqrt (∫ τ : ℝ, (1 + |τ| / ν) ^ (-2 : ℝ)) * ν⁻¹ * m.uIn +
                        ν⁻¹ * m.gL2)) →
          m.supU + Real.sqrt ν * m.gradL2 + m.wL2 ≤
            C_mod * ν⁻¹ * (m.uIn + ν ^ (-(1 / 2 : ℝ)) * m.gL2)) →
      ∃ (S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P)
        (R : ℂ → SolenoidalSpace P →L[ℂ] SolenoidalSpace P),
        IsSemigroup P ν S ∧
        (∀ s : ℂ, -γ * ν < s.re → IsResolvent P ν s (R s)) ∧
        (∀ t : ℝ≥0, ‖S t‖ ≤ C_mod * ν⁻¹ * Real.exp (-(γ * ν * (t : ℝ)))) ∧
        (∀ (s : ℂ), 0 ≤ s.re → ‖R s‖ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖S t.toNNReal‖)
  /-- Section 7 steady angular-order-1 witnesses on periodic pipes and continuous-at-zero
      fiberwise inverse + frequency-band synthesis on the infinite pipe (`δ`-band extraction
      and Laplace tail truncation are proved in `Sharpness`). -/
  steady_disk_order1 :
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
      (∃ r1 r2 : ℝ, 0 < r1 ∧ r1 < r2 ∧ r2 < 1 ∧
        (∀ r, r ≤ r1 ∨ r2 ≤ r → χ r = 0) ∧ (∃ r ∈ Set.Ioo r1 r2, χ r ≠ 0)) →
      ∃ g0_norm w0_norm : ℝ, 0 < g0_norm ∧ 0 < w0_norm ∧
        (∀ (b : ℝ) (hb : 1 ≤ b) (ν : ℝ), 0 < ν →
          ∃ u g : SolenoidalSpace (.periodic b hb),
            Generator (.periodic b hb) ν u.1 (-g.1) ∧
            ‖g‖ ^ 2 = b * g0_norm ^ 2 ∧
            b * (2 * w0_norm / ν ^ 2) ^ 2 ≤ ‖u‖ ^ 2) ∧
        (∀ (ν : ℝ), 0 < ν →
          ∃ (uFiberNorm : ℝ → ℝ),
            ContinuousAt uFiberNorm 0 ∧
            2 * w0_norm / ν ^ 2 ≤ uFiberNorm 0 ∧
            ∀ (δ : ℝ), 0 < δ → (∀ l ∈ Set.Ioo (-δ) δ, w0_norm / ν ^ 2 ≤ uFiberNorm l) →
              ∃ u g : SolenoidalSpace .infinite,
                Generator .infinite ν u.1 (-g.1) ∧
                ‖g‖ ^ 2 = (2 * δ) * g0_norm ^ 2 ∧
                (2 * δ) * (w0_norm / ν ^ 2) ^ 2 ≤ ‖u‖ ^ 2)

/-- **Nonlinear PDE Inputs for Section 8 (Theorem 1.2 only)**: periodic-lift local slab Stokes
    regularity, slab summation, transport-Stokes pressure/trace bound, and strong evolution at
    the strictly smaller decay rate `γ / 2 < γ` (avoiding the exact spectral edge). -/
structure NonlinearPDEInputs where
  C_slab_stokes : ℝ
  C_slab_stokes_pos : 0 < C_slab_stokes
  local_slab_stokes :
    ∀ (P : Pipe) (v g : Velocity P), StokesGraph P v g →
      ∀ a : ℝ, slabH2Sq P a (a + 1) v ≤
        C_slab_stokes * (slabL2Sq P (a - 3 / 2) (a + 5 / 2) g + slabH1Sq P (a - 3 / 2) (a + 5 / 2) v)
  slab_sum_infinite :
    ∀ (u : Velocity .infinite),
      Summable (fun k : ℤ => slabL2Sq .infinite (k : ℝ) ((k : ℝ) + 1) u) ∧
      (∑' k : ℤ, slabL2Sq .infinite (k : ℝ) ((k : ℝ) + 1) u) = ‖u‖ ^ 2 ∧
      (∀ k : ℤ, slabL2Sq .infinite ((k : ℝ) - 3 / 2) ((k : ℝ) + 5 / 2) u ≤
        ∑ j ∈ Finset.Icc (k - 2) (k + 2), slabL2Sq .infinite (j : ℝ) ((j : ℝ) + 1) u)
  slab_sum_periodic :
    ∀ (b : ℝ) (hb : 1 ≤ b) (u : Velocity (.periodic b hb)),
      (‖u‖ ^ 2 ≤ ∑ k : Fin (Nat.ceil b), slabL2Sq (.periodic b hb) (k.1 : ℝ) ((k.1 : ℝ) + 1) u) ∧
      (∑ k : Fin (Nat.ceil b), slabL2Sq (.periodic b hb) ((k.1 : ℝ) - 3 / 2) ((k.1 : ℝ) + 5 / 2) u ≤ 10 * ‖u‖ ^ 2)
  C_neumann_trace : ℝ
  C_agmon_slab : ℝ
  C_energy_H1 : ℝ
  C_neumann_trace_pos : 0 < C_neumann_trace
  C_agmon_slab_pos : 0 < C_agmon_slab
  C_energy_H1_pos : 0 < C_energy_H1
  stokes_pressure_trace_bound :
    ∀ (P : Pipe) (v Av : Velocity P), StokesGraph P v Av →
      ∃ wallTrace : ℝ, 0 ≤ wallTrace ∧
        wallTrace ≤ C_neumann_trace * normGrad P v ^ (1 / 2 : ℝ) * normH2 P v ^ (1 / 2 : ℝ) ∧
        transportStokesPair P v Av ≤ C_neumann_trace * (normGrad P v ^ 2 + normGrad P v * wallTrace)
  strong_evolution :
    ∀ (γ C_L2 C_adv : ℝ), 0 < γ → 0 < C_L2 → 0 < C_adv →
      ∃ C_w : ℝ, 0 < C_w ∧
        ∀ (P : Pipe) (ν : ℝ), 0 < ν → ν ≤ 1 →
          (∃ S : ℝ≥0 → SolenoidalSpace P →L[ℂ] SolenoidalSpace P,
            IsSemigroup P ν S ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ C_L2 * ν⁻¹ * Real.exp (-(γ * ν * (t : ℝ)))) →
          (∀ v Av : Velocity P, StokesGraph P v Av →
            transportStokesPair P v Av ≤
              C_adv * (normGrad P v ^ 2 + normGrad P v ^ (3 / 2 : ℝ) * ‖Av‖ ^ (1 / 2 : ℝ))) →
          ∀ (u_in : Velocity P), Solenoidal u_in → IsRealField P u_in → InH10 P u_in →
            ∃ (E : StrongSpace P) (u_lin : E.Carrier) (B : E.Carrier → E.Carrier → E.Carrier),
              E.supL2 u_lin + Real.sqrt ν * E.L2H1 u_lin + E.L2W u_lin ≤ C_w * ν⁻¹ * ‖u_in‖ ∧
              E.supH1 u_lin ^ 2 + ν * E.L2H2 u_lin ^ 2 ≤
                C_energy_H1 * (normH1 P u_in ^ 2 +
                  C_adv * (E.L2H1 u_lin ^ 2 + E.L2H1 u_lin ^ (3 / 2 : ℝ) * E.L2H2 u_lin ^ (1 / 2 : ℝ)) +
                  E.L2W u_lin * E.L2H2 u_lin) ∧
              (∀ u₁ u₂ v : E.Carrier, B (u₁ + u₂) v = B u₁ v + B u₂ v) ∧
              (∀ u v₁ v₂ : E.Carrier, B u (v₁ + v₂) = B u v₁ + B u v₂) ∧
              (∀ u v : E.Carrier,
                let g_L2 := C_agmon_slab * E.L2H1 u ^ (1 / 2 : ℝ) * E.L2H2 u ^ (1 / 2 : ℝ) * E.supH1 v
                E.supL2 (B u v) + Real.sqrt ν * E.L2H1 (B u v) + E.L2W (B u v) ≤
                  C_w * ν⁻¹ * (ν ^ (-(1 / 2 : ℝ)) * g_L2) ∧
                E.supH1 (B u v) ^ 2 + ν * E.L2H2 (B u v) ^ 2 ≤
                  C_energy_H1 * (
                    C_adv * (E.L2H1 (B u v) ^ 2 + E.L2H1 (B u v) ^ (3 / 2 : ℝ) * E.L2H2 (B u v) ^ (1 / 2 : ℝ)) +
                    (E.L2W (B u v) + g_L2) * E.L2H2 (B u v))) ∧
              (∀ x : E.Carrier, x = u_lin + B x x →
                let u_phys : ℝ≥0 → Velocity P := fun t => (Real.exp (-((γ / 2) * ν * (t : ℝ))) : ℂ) • E.eval x t
                IsStrongNSSol P ν u_in u_phys ∧
                ∀ u' : ℝ≥0 → Velocity P, IsStrongNSSol P ν u_in u' → u' = u_phys)

/-! ## 7. Main Theorems (Compared Statements) -/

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
          (⨆ τ : ℝ, ‖R τ‖) ≤ C * ν ^ (-2 : ℝ) := by
  sorry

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
  sorry

end PipePeakGrowth
