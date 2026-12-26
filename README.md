# What local photon counts reveal about Gaussian entanglement

**Revision of 26 December 2026.** The byline, dedication and contribution statement have been standardized. The statements, assumptions and proof arguments are unchanged.

Ali Reza Motavalli · Independent research preprint · revised December 2026

[Current paper (PDF)](photons.pdf) · [LaTeX](photons.tex) · [Complete reproducibility archive](local_photon_counting_complete.zip) · [Checksums](SHA256SUMS)

Previous preprint (22 December 2026): [PDF](https://github.com/alirezmota-zo/local-photon-counting/blob/e9ba2d60c0211c521b8945c82e27fcd7c4d9d9f4/photons.pdf) · [TeX](https://github.com/alirezmota-zo/local-photon-counting/blob/e9ba2d60c0211c521b8945c82e27fcd7c4d9d9f4/photons.tex) · [original archive](https://github.com/alirezmota-zo/local-photon-counting/blob/e9ba2d60c0211c521b8945c82e27fcd7c4d9d9f4/local_photon_counting_complete.zip). Original repository proof sources and checks remain in place; new sources and exact replay receipts are in the current complete archive.

## Revised contribution
Theorems 2.2 and 2.3 replace exponential setting enumeration in the exact
one-all-zero-probability measurement convention with two polynomial-size designs.
For N modes, p=N(2N+1): 2p+1 fixed rational mixed loads identify every
positive-definite covariance modulo parity and preserve normalized determinant
coefficient secants with a menu-dependent positive constant. At least p fixed
scalar settings are necessary for covariance identification. The adaptive
pure design uses at most 3N+9 binom(N,2)+beta_k settings of size at most k;
beta_k is the rank of the graph's short-cycle span. Only two adaptive rounds
are needed; cycle settings use exact rational parameters in [1,2], local
pure-load determinant one and trace at most six. Corollary 2.5 gives
exactly 2^(beta-beta_k) maximal global parity ambiguity, attained at any
positive per-site occupation ceiling, and the minimum observation cutoff.
Corollary 2.4 gives an explicit conservative contrast bound
4 * 10368^(-h) * product of maximum absolute cross-block entries
on an h-cycle, with a probability contrast when both candidates are
physical and occupation-bounded. The full-table covering-array remark concerns all-sites per-shot readout,
not the named k-site model or scalar-setting lower bound. Full binary tables,
finite-shot stability, efficiency of generic-menu construction and uniform
dependence of constants on N are separate questions. The existing entropy
obstruction and bounds are retained, with earlier companion work cited.

## Exact verification and limitations
The earlier public manuscript (Git blobs: TeX 6617fa8eede6dda410fefa69392f3fee67913c86,
PDF 4dc45348a6faf7485a8950cf02f0813f257754a1, archive
c1d8522ed3d0c7a2b93d9b138f9ed0aaa743a55d) used 63 Lean modules.
The preserved historical archive and source are included. See the
original verification logs and axiom report in historical/.

Nine additive modules use Lean 4.34.1 and the existing pinned Mathlib:
- full_load_restriction (within namespace
  SpectralGap.Optics.FullLoad): actual real block-matrix deletion,
  via scaled determinant continuity on nonzero scalar parameters.
  Premise: equality of full hot-load determinants for every nonzero parameter.
- determinant_pick (same namespace):
  arbitrary matrices over real univariate polynomials of entry natDegree<=2.
  Distinct determinant polynomials imply a positive-grid nonzero contrast
  within 2*matrix-dimension+1 grid points.
- actual_scaled_pure_pick (same namespace):
  actual quadratic scaled pure probe matrices on Bool × V, including
  entrywise polynomial evaluation, degree bounds and 4|V|+1 grid.
  Premise: determinant polynomials are unequal.

- all_load_parity: actual site indexing/reordering, complementary load
  elimination and existing three-probe theorem. Premises: SPD inputs
  and equality of all real symmetric full local-load determinants.
- fullPoly_parity: actual multivariate determinant polynomial and exact
  evaluations; equality as polynomials implies common site signs for SPD.
- bounded_pure_pick: actual affine shear-scaled pure-load determinant
  contrast, degree <=2h and rational grid in [1,2] (2h+1 points).
  Premise: nonzero projected scalar determinant contrast. Also
  probe_trace_le_six checks the scalar load trace inequality.
- binary_character_fiber_card: exact cardinality of a binary character
  extension fiber from a subspace W to M, 2^(dim M-dim W).

- two_edges_choose: actual common three-point choice retaining at least
  one sixth of the supplied maximum coefficient norm on each of two
  independent affine vector functions; lagrange_abs_bound: exact
  interpolated absolute-weight inequality; extrapolation_constant:
  factorial bound (8h)^(2h)/(2h)! <= 144^h.
- vacuum_contrast: exact scalar probability contrast from positive
  determinants and a common square-root ceiling.

All nine strictly compiled and passed native LeanChecker directly.
The target declarations use propext, Classical.choice and Quot.sound only.
No new axioms or admitted proofs. The code does NOT formalize the
semialgebraic dimension argument, invariance of domain, closed-form
pair reconstruction, graph-to-cycle-character correspondence, cycle
basis construction and projected-cycle nonzero contrast, greedy-cycle assembly, exact Lagrange-node
weight product calculation, trace-to-determinant upper bound, full-table
covering arrays, or the physical Gaussian overlap/transmissivity and
strictly physical graph witness conventions. The existing ThreeVacuum
theorem checks exact parity characterization for positive definite
real covariances. The manuscript states all written mathematical
and physical inputs.

The additional dependency-free Python 3 script check_polynomial_settings.py
uses exact rational arithmetic on 128 chordless cycles (lengths 3–10,
280 rank-one edge blocks). It checks the projected cycle determinant
contrast, constructive choice of three-point directions and finite
bounded parameter search, quantitative 1/6 retention, exact Lagrange
identity, trace ceiling and 10368^-h determinant contrast. Ninety-two
instances maximize raw determinant contrast at t>1. It also checks 100 exact closed-form pair inversions with zero,
singular and full-rank cross blocks, and four common two-number-grid
odd-cycle obstructions. These are illustrations,
not a generic statistical guarantee. Run:
    python3 check_polynomial_settings.py
The original checks are unchanged in historical/.

## Reproduction
The baseline lean/lakefile.toml and lean-toolchain record original
dependencies. A fresh source replay of 72 modules was run against preinstalled pinned
Mathlib (66-module closure (63 original + 3 additive), 4 fresh additions, 2 independent new
Mathlib proofs); instructions for replay-source.py are in that file.
No compiled .olean objects or third-party dependency caches are distributed.

The preprint is unrefereed. Ali Reza Motavalli
contributed to problem selection, critical interrogation of intermediate
arguments and direction of solution strategies. OpenAI Codex assisted with
mathematical development, formalization, computation and drafting; Gemini
assisted with mathematical critique and refinement.

## Revision record

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
