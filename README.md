# Worst-Case Energy Growth in Linearized Pipe Flow Proven to Scale as the Reynolds Number Squared

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/LWDDW.XSPQS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25682286  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25673497

## Abstract

We study small disturbances of laminar flow in a circular pipe with no-slip walls, driven by a fixed pressure gradient (Hagen–Poiseuille flow), at high Reynolds number R. For the linearized equations we prove that the supremum of the kinetic energy gain over all times and all initial disturbances is of order R²: it lies between cR² and CR² with absolute constants c, C > 0. The L² norm of the velocity disturbance is amplified at most by the factor CR exp(−ct/R) at time t. The largest velocity response to a time-harmonic force, that is, the supremum of the resolvent norm on the imaginary axis, is of order R² as well. These bounds hold with the same constants on the infinite pipe and on all periodic pipes whose axial period is at least one pipe radius. The upper bounds are uniform in all wave numbers, and the lower bounds concern the suprema over all disturbances and forces. The proof subtracts the transported Stokes flow and estimates the two factors of energy production separately, using a cancellation in the wall corrector. For waves of length comparable to R or longer it passes to a singular limit and takes computer-assisted results of Chandler as an input. For the nonlinear Navier–Stokes equations, real divergence-free initial disturbances that vanish on the wall and have H¹ norm at most cR⁻⁴ give unique global strong solutions, and the flow returns exponentially to the laminar profile, again uniformly in the length of the pipe.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_pipe_flow_energy_growth/tree/main/lean

## Contents

- `paper/pipe_flow_energy_growth_v2.pdf`: the paper (v2, 13 pages).
- `paper/pipe_flow_energy_growth_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `licenses/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `licenses/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_energy_growth/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_energy_growth/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (26 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 09:22:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_energy_growth/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_energy_growth/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 02:29:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981784** (`2026-12-27 03:17:11 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_energy_growth/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_energy_growth/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 10:05:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981823** (`2026-12-27 10:32:24 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
