<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This is a partial proof. Lean derives Theorem 1.1, and Theorem 1.2 for the velocity without the pressure, from cited results from the literature and from assumed hypotheses of this paper's own proof (listed below; no custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the library compiles, and Lean's kernel checks every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 2 compared theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pipe_flow_energy_growth/
<!-- LIVE-LINKS-END -->

# Worst-Case Energy Growth in Linearized Pipe Flow Proven to Scale as the Reynolds Number Squared

Theorem numbers as in version 1 of the paper.

[Version 1 of the paper](https://doi.org/10.5281/zenodo.25673498) is by Dave Goel. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_pipe_flow_energy_growth).

This is a partial proof. Lean derives Theorem 1.1, and Theorem 1.2 for the projected velocity without the pressure, using only Lean's three standard axioms, with no custom Lean axioms declared, from cited external results and from twelve assumed hypotheses of this paper's own proof (several of which bundle multiple steps; `modal_to_semigroup` alone covers most of the passage from the flow to mode estimates in Sections 2–4 and 6). Cited external results and bundled consequences of unformalized paper steps are not formalized in Lean and enter explicitly as named theorem-parameter structures (`CWZGoelInputs`, `StandardPDEInputs`, `NonlinearPDEInputs`, and `ChandlerInputs`).

## The two compared results

Both compared theorems act on the unit circular pipe `Ω = 𝔻 × Z` where `Z = ℝ` (the infinite pipe) or `Z = ℝ/(bℤ)` with axial period `b ≥ 1`, equipped with unnormalized Lebesgue volume measure, complex `L²(Ω)³` velocity space, solenoidal Hilbert space `ℋ`, inhomogeneous `H¹` and `H²` norms, no-slip space `H¹₀(Ω)³`, positive Dirichlet Stokes operator `A = -ℙ Δ`, and linearized Hagen--Poiseuille generator `ℒ_ν u = -ν A u - ℙ(V ∂_z u - 2 W(u) e_z)` around `V(r) = 1 - r²` with viscosity `ν = R⁻¹`.

### Theorem 1.1 · `PipePeakGrowth.theorem_1_1`

Given `hCWZ : CWZGoelInputs`, `hPDE : StandardPDEInputs hCWZ`, and `hCh : ChandlerInputs`, there exist constants `c, C, ν_* > 0` depending only on the given input records (not on `ν` or the pipe length) such that on the infinite pipe and on every periodic pipe of length `b ≥ 1`, for every `0 < ν ≤ ν_*`, the linearized operator `ℒ_ν` generates a strongly continuous semigroup `S_ν(t)` on `ℋ` with imaginary-axis resolvent `R(iτ) = (iτ - ℒ_ν)⁻¹` satisfying:

- `(1.2)` `‖S_ν(t)‖ ≤ C ν⁻¹ exp(-c ν t)` for all `t ≥ 0`;
- `(1.3)` `c ν⁻² ≤ sup_{t ≥ 0} ‖S_ν(t)‖² ≤ C ν⁻²` (with `BddAbove` proved explicitly);
- `(1.4)` `c ν⁻² ≤ ‖R(0)‖ ≤ sup_{τ ∈ ℝ} ‖R(iτ)‖ ≤ C ν⁻²` (with `BddAbove` proved explicitly).

### Theorem 1.2 · `PipePeakGrowth.theorem_1_2`

Given `hCWZ : CWZGoelInputs`, `hPDE : StandardPDEInputs hCWZ`, `hNL : NonlinearPDEInputs`, and `hCh : ChandlerInputs`, there exist constants `ε, c, C, ν_* > 0` depending only on the given input records (not on `ν` or the pipe length) such that on the infinite pipe and on every periodic pipe of length `b ≥ 1`, for every `0 < ν ≤ ν_*`, every real solenoidal no-slip initial datum `u_in ∈ H¹₀ ∩ ℋ` with `‖u_in‖_{H¹} ≤ ε ν⁴` admits a global strong solution `u` of the perturbed no-slip Navier--Stokes equations `(1.1)` projected onto `ℋ`, unique among real-valued global strong solutions of the projected equation, continuous in `H¹₀ ∩ ℋ` and locally square-integrable in `H²`, satisfying the weighted decay estimate `(1.5)`:

`sup_{t ≥ 0} exp(c ν t) (ν ‖u(t)‖₂ + ν^(5/3) ‖u(t)‖_{H¹}) + ν^(13/6) ‖exp(c ν t) u‖_{L²_t H²} ≤ C ‖u_in‖_{H¹}`.

Pressure reconstruction and uniqueness of the pressure up to functions of time are not stated in Lean.

## What is proved inside Lean

From the explicit parameter records below, Lean proves:

- Section 2 conditional mode lemmas (`modal_energy_basic`, `modal_energy_from_product`, `modal_high_freq_or_box`, `modal_high_freq_direct`) for `ModalData` 14-tuples assuming separate supremum and dissipation energy inequalities, transverse Poincare, viscosity/weight restrictions (`0 < ν ≤ 1`, `0 ≤ γ ≤ λ₁ / 4`, `λ₁ > 0`), and either both bounds in `(2.5)` (with nonnegative constant) or the high-frequency condition (with the angular gradient and component bounds in the high-frequency case), plus `uniform_stokes_H2` from the assumed periodic-lift slab bounds.
- Section 3 and 4 multiplier bounds (`axisym_short_wave_multiplier`, `lemma_4_1_err`, `lemma_4_2_walldecay`, `nonaxisym_wall_cancel`, `nonaxisym_short_wave_multiplier`) for data satisfying the predicates `AxisymRadialSystem` or `NonAxisymRadialSystem` together with the short-wave parameter restrictions (`ν, ℓ > 0`, `q ≥ 1`, `ℓ³ ≤ 9 q`, `0 ≤ γ`, nonnegative source size, and `γ ≤ q / 4` in the axisymmetric case; Lean does not prove that the pipe flow satisfies these predicates).
- Section 5 variational Dirichlet eigenvalue lower bound `n² ≤ dirichletSq n` (`dirichletSq_ge_sq`), radial integration-by-parts parameter inequalities `(5.5)`–`(5.6)` with the variational definition `dirichletSq` of `j_n²` (identification with the first Bessel zero is unproved; `limiting_radial_parameter_bounds`), closed-face box exclusion, and strict limiting contour-sign exclusion via analyticity and `(5.7)` (`lemma_5_1_limit`, excluding nonzero velocities).
- Section 6 real scaling linearity of `ScaledDiskSol`, explicit `π/4` rotation of the assumed tested energy identity yielding eq. `(6.3)` for `|Re σ| ≤ 1`, `0 < κ ≤ K`, `M ≥ max(1, 4 (C_bog K)²)`, and `M ν² ≤ 1` (`scaled_disk_compact_est`), and the uniform long-wave a priori resolvent estimate (`prop_6_1_long_wave`, for fixed `K > 0`, `0 < ν ≤ ν_K`, and given solutions, using the assumed tested identity, assumed compactness passage, and Lemma 5.1; resolvent existence is not proved).
- Section 7 construction of a smooth radial bump, extraction of a positive frequency band `δ > 0` from the assumed `ContinuousAt uFiberNorm 0` (`steady_resolvent_lower_bound`, for a given `IsResolvent P ν 0 R0` with `ν > 0`), and Laplace tail truncation (`laplace_tail_energy_lower_bound`, assuming semigroup-norm integrability, proved in `LongWave.lean`) yielding the matching `c ν⁻²` lower bounds on both the steady resolvent and peak kinetic energy gain.
- Section 8 derivation of Lemma 8.1 (`lemma_8_1_stokespress`) from `uniform_stokes_H2` and the assumed pressure-trace pairing bound, the numerical implication underlying `(8.2)` via Young `(4, 4/3)` given the energy estimates, and the geometric Banach fixed-point contraction on the ball of radius `2 C_X ‖u_in‖_{H¹}` for initial data `‖u_in‖_{H¹} ≤ ε ν⁴` (`nonlinear_theorem_1_2_of_linear`).

## What is assumed

No custom Lean axioms are declared. The external cited results and assumed paper-specific hypotheses listed below are not formalized in Lean; they are passed as theorem parameters in four explicit structures defined in [`PipePeakGrowth/Defs.lean`](PipePeakGrowth/Defs.lean) (and repeated verbatim in [`RegistryChallenge.lean`](RegistryChallenge.lean)):

### 1. External cited literature inputs

1. **`ChandlerInputs`** — J. Chandler, *Linear stability of Hagen--Poiseuille flow at every Reynolds number* ([doi:10.5281/zenodo.25445398](https://doi.org/10.5281/zenodo.25445398), December 18, 2026): Theorem 1.1 (`linearStability`, fixed-Reynolds-number exponential decay with length-independent constants), Chandler §3 scalar exclusion specialized to `ℓ = 0` (`zeroNonzero`, using Computation 3.1 for `κ > 0`), Computations 6.1–6.2 (`hboxes`), Computations 7.1 and 7.3 (`hstart`, `hwall`), and integrated contour monotonicity (`hderiv`). Scalar exclusion (`zeroNonzero`) is specialized to `ℓ = 0, κ > 0`; closed-box separation (`hboxes`) allows `ℓ ≥ 0`; box coverage (`hboxes`) and large-product contour tests (`hstart`, `hderiv`, `hwall`) require `ℓ > 0`, together with the individual box and contour restrictions from Chandler.
2. **`CWZGoelInputs`** (eight positive constants with `K0 ≥ 1` only, NOT a theorem record) — motivated by Q. Chen, D. Wei, and Z. Zhang, *Linear stability of pipe Poiseuille flow at high Reynolds number regime*, Comm. Pure Appl. Math. 76 (2023), 1868–1964 ([arXiv:1910.14245](https://arxiv.org/abs/1910.14245)) and D. Goel, *Laminar 3D periodic pipe flow resists turbulence below a power-law threshold at high Reynolds number*, v2 ([doi:10.5281/zenodo.25664026](https://doi.org/10.5281/zenodo.25664026)). `CWZGoelInputs` holds ONLY eight positive constants (`cStar`, `C1`, `C2`, `C3`, `K0 ≥ 1`, `nu0`, `C_cwz`, `c_exp`) and contains no estimate. The radial equations `(3.3)` and `(3.5)`, forcing formulas, and source bound `(3.6)` are not formalized; the predicates `AxisymRadialSystem` and `NonAxisymRadialSystem` contain both cited CWZ/Goel bounds and this paper's own estimates for `‖λ‖ > 2`, recovering velocity, and coercivity, entering `theorem_1_1` exclusively through `StandardPDEInputs.modal_to_semigroup` (fixed to `hCWZ`).
3. **Standard textbook PDE/functional-analysis facts inside `StandardPDEInputs`** (Sohr 2001, Brezis 2011): uniqueness of weak derivatives (`weakD_unique`, `discD_unique`), transverse Poincare inequality (`transverse_poincare`), and the Stokes form bound (`stokes_form_bound`).

### 2. Assumed hypotheses covering steps of this paper's own proof

Twelve fields across `StandardPDEInputs` (7 linear fields used by both theorems) and `NonlinearPDEInputs` (5 nonlinear/slab fields used by Theorem 1.2 only) assume bundled consequences of steps argued in the paper rather than proving them in Lean:

- `bogovskii_tested_identity`: assumes, for `0 < ν ≤ 1`, `κ > 0`, `M ≥ 1`, and `M ν² ≤ 1`, an unrotated complex energy identity on `ScaledDiskSol` (6.2) with four existential complex error terms and bounds (no Bogovskii operator is defined in Lean; Section 6); Lean proves the `π/4` rotation and eq. `(6.3)`.
- `disk_compactness`: assumes the compactness passage from a normalized sequence of solutions of `(6.2)` (with `ν_j > 0`, `ν_j → 0`, `Re σ_j → 0`, bounded `σ_j`, bounded positive `κ_j`, normalization `‖a_j‖² + M ‖w_j‖² = 1` for fixed `M ≥ 1`, forcing tending to zero, and a uniform gradient bound) to a nonzero solution of `(5.1)` (Section 6).
- `disc_zero_kappa_inj`: assumes the `κ = 0` exclusion of Lemma 5.1 (Section 5.1).
- `limiting_disk_angular_mode`: assumes the reduction of a nonzero solution of `(5.1)` at `κ > 0` to either the `n = 0` scalar ODE with zero moment or the `n ≥ 1` radial system `(5.2)` (Section 5.1); Lean proves `(5.5)`–`(5.6)` (with variational `dirichletSq`) and excludes both cases.
- `frobenius_ode_continuation`: assumes the Frobenius regular germ `(5.4)`, common nonzero trace at `matchPoint`, analyticity and pointwise nonvanishing on the right half-plane, and convergent `ℓ → 0⁺` regular and wall continuations of `(5.3)` (Sections 5.1–5.3).
- `modal_to_semigroup`: assumes the passage from conditional numerical mode estimates on `ModalData`, fixed-viscosity stability, and the scaled disk estimate to the semigroup with bound `(1.2)`, the resolvent on `Re s > -γ ν`, and the integral bound `‖R(s)‖ ≤ ∫ ‖S(t)‖ dt` for `Re s ≥ 0` (no map from a flow to `ModalData` is formalized; Sections 2–4 and 6).
- `steady_disk_order1`: assumes steady witnesses with the required norm bounds on periodic pipes (motivated by the order-one construction; no angular order or link to the bump is enforced in Lean) and, on the infinite pipe, a function `uFiberNorm` continuous at `0` with a lower bound there such that a lower bound on a band gives a flow and force on the pipe (Lean does not identify `uFiberNorm` with a fiber operator norm; Section 7).
- `local_slab_stokes`, `slab_sum_infinite`, and `slab_sum_periodic` (Theorem 1.2 only): assume the periodic-lift local Stokes `H²` estimate and unit-slab summation steps argued in Section 2 for `(2.1)`.
- `stokes_pressure_trace_bound` (Theorem 1.2 only): assumes an existential number `wallTrace` bounded by `C ‖∇v‖^(1/2) ‖v‖_{H²}^(1/2)` controlling `transportStokesPair P v Av` (Section 8, Lemma 8.1; Lean does not tie `wallTrace` to `∂_n v`).
- `strong_evolution` (Theorem 1.2 only): assumes, at decay weight `γ / 2 < γ`, an abstract complete normed space `StrongSpace P` with an evaluation map (`eval_mem`/`eval_H2`) and five size functions (`L2H1` and `L2W` are not identified with flow norms), `u_lin` and biadditive `B`, numerical analogues of `(2.3)` and the `A u` energy and forcing estimates for the abstract evolution, and fixed-point recovery and uniqueness among real projected strong solutions (Section 8).

## Scope

- Theorem 1.1 distinguishes velocity semigroup gain (`O(R)`), kinetic energy gain (`≍ R²`), and harmonic response / imaginary-axis resolvent norm (`≍ R²`), and does not claim attainment of the suprema, sharp numerical leading constants, or identification of maximizing modes. The paper's remark that the kinetic energy supremum in `(1.3)` is the same for real disturbances is not stated separately in Lean.
- At fixed finite period, sharp growth restricted to nonzero axial frequencies alone is not claimed.
- Theorem 1.2 formalizes projected velocity solutions on `ℋ`, unique among real-valued global strong solutions, with a sufficient `H¹` data threshold of order `ν⁴ = R⁻⁴`; it omits pressure reconstruction/uniqueness modulo functions of time and does not claim nonlinear optimality, a sharp transition threshold, or transition to sustained turbulence.
- Lemmas 4.1, 4.2, 5.1, 8.1 and Proposition 6.1 have library lemmas outside the two-theorem comparison in `RegistryChallenge.lean`. Prior-work discussion, numerical constants from simulations, and open questions are outside the formalization (see [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv)).

## How to verify the proofs

Install Lean 4 through [elan](https://github.com/leanprover/elan) and have Python 3, Bash, Git, and GNU coreutils available. From this folder run

```bash
./scripts/check.sh
```

The script verifies `FROZEN_STATEMENTS_SHA256SUMS` (which locks the locations of the two open proof lines in `RegistryChallenge.lean`), scans all Lean sources for forbidden constructs (counting two matching `sorry` lines in `RegistryChallenge.lean`), builds the library and solution, and verifies that every mapped declaration in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) depends only on Lean's three standard axioms. The last line on success is `PASS Build, source scan and mapped declaration audit.`

To compare the proved theorems with the stated declarations using Lean's kernel and `nanoda`, run

```bash
lake comparator
```

[`RegistryChallenge.lean`](RegistryChallenge.lean) contains the self-contained definitions and the two compared theorem statements with open proof bodies. [`RegistrySolution.lean`](RegistrySolution.lean) re-exports their proofs from [`PipePeakGrowth.lean`](PipePeakGrowth.lean). [`PrintAxioms.lean`](PrintAxioms.lean) prints the types and axiom dependencies of both main theorems.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the proof guide, module map, and exact correspondence with the paper and cited sources, and [`NOTICE`](../NOTICE) for Apache-2.0 attribution of adapted definitions.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
