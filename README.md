# What local photon counts reveal about Gaussian entanglement

Ali Reza Motavalli · Independent researcher · 22 December 2026 · Preprint

[Paper](photons.pdf) · [LaTeX](photons.tex) · [Three probes](lean/ThreeVacuum.lean) · [Adaptive impossibility](lean/PhotonRisk.lean) · [Compilation](verification.txt) · [Kernel replay](kernel-replay.txt) · [Checks](checks.txt)

## What is proved

**Three settings per oscillator.** For centered Gaussian states, three fixed orientations of the same squeezed vacuum probe suffice to determine all joint photon-count distributions obtainable after separate centered Gaussian channels on sets of at most k sites. The comparison uses every assignment of settings on every tested set. This gives 3^s joint settings on a fixed set of s sites. The ambiguity on each set consists exactly of independent site signs. Two fixed centered pure vacuum probes fail already for a pure one-mode input.

**Related work.** [Banchi and Andersen, Appendix C](https://arxiv.org/pdf/2612.27128#page=10) give a two-mode pair with identical photon statistics in a fixed basis. Section 2 shows that applying the first local squeezed setting to both modes separates this pair. The exact probabilities are checked in the supplement. The large matrices and the growing-cutoff separation come from the [previous preprint](https://doi.org/10.5281/zenodo.25519514). This paper analyzes the full measurement ambiguity and how it limits entropy inference.

**Adaptive counting.** At any fixed positive bound E on mean occupation per site, there are connected pure Gaussian pairs that give identical data and have an extensive gap in either entropy on the same half. With any fixed even b ≥ max(2, 1000/E), the worst-case expected absolute error is at least 3N/(40b) nats, and the worst-case probability of error at least that large is at least one half. This holds for any finite number of fresh copies with adaptive choices and common processing. The construction lets k grow on the order of √(log log N). Corollary 3.2 gives a bound under perturbations of the conditional output laws and target entropies.

The measurement model allows separate centered Gaussian channels, including local squeezers. It excludes displacements, inter-site interferometers, and multiple queries on the same copy. The impossibility theorem concerns estimation across a macroscopic cut. It imposes no computational restrictions on the estimator.

**Polynomial cutoffs.** Under the occupation bound, exact agreement in the counting model forces the entropy gap per site on a half to be at most g(E) log(N)/⌊(k−1)/2⌋. Thus it vanishes at k = ⌊N^α⌋ for every fixed α > 0. With just matching small spectra, analogous obstructions hold on every cut of bipartite shears and for generic weights on any fixed shear support. See Propositions 4.3 and 4.4 for the hypotheses, including the exact cycle cancellations that an exceptional example would require.

**Von Neumann rates.** Impose a separate fixed ceiling L > 1 on every squared symplectic eigenvalue across every cut. Theorem 5.1 bounds the gap on matched mode lists by 32 L D / m² with D the unnormalized counting discrepancy and m = ⌊k/4⌋. For N ≤ k^p with fixed p > 1, the three classes in Theorem 5.3 have maximal half-system gap per site between c(L) k⁻³ and C(p,L) log(k) k⁻³. Thus the power exponent is 3, with a logarithmic factor unresolved. On the specified folded cubes with matrix edge weights, the exact order is k⁻⁵ᐟ².

## What remains open

* The existence of a pair with bounded site occupation, identical small spectra through a polynomial cutoff and an extensive gap for unrestricted Gaussian states.
* The exact universal exponent under the spectral ceiling with no size restriction. The lower bound is of order k⁻⁵ᐟ² and the upper bound of order k⁻². Conditional estimates for specific classes do not decide between them.

## Lean scope

The project has 63 modules, including 41 from the [preceding preprint](https://doi.org/10.5281/zenodo.25519514). Each was compiled with Lean 4.34.1 and then replayed against its imports using LeanChecker. The reported declarations depend only on propositional extensionality, classical choice and the quotient axiom.

| Entry point | Checked content |
|---|---|
| [ThreeVacuum](lean/ThreeVacuum.lean) | `three_characterization` proves equivalence between equality of three product vacuum formulas and common site signs for positive definite real covariances. `three_barrier` and `three_rate` specialize the quantitative estimates to these data. |
| [SchurProbe](lean/SchurProbe.lean), [SchurStep](lean/SchurStep.lean), [ProbePositive](lean/ProbePositive.lean) | Elimination at one site, recovery of the fourth probe and positivity of the partial probe matrices. |
| [Vacuum](lean/Vacuum.lean), [OpticalLimit](lean/OpticalLimit.lean), [Minors](lean/Minors.lean), [Projection](lean/Projection.lean) | Determinant interpolation, limiting projections, sign recovery from principal minors and simultaneous sign choice for all projections. |
| [PhotonPair](lean/PhotonPair.lean) and [PhotonLaw](lean/PhotonLaw.lean) | `photon_cutoff` builds fixed-energy matrix witnesses for every cutoff. `Witness.local_data` gives matching mode multisets and photon coefficients after separate centered channels. The fixed half has both entropy gaps at least 3N/20, with site occupation at most 1321/4. |
| [PhotonRisk](lean/PhotonRisk.lean) and [PhotonRobust](lean/PhotonRobust.lean) | `operational_cutoff` and `Witness.robust` give the statistical lower bounds at base radius 3N/40 for discrete strategies with normalized probability laws realizing the Gaussian coefficients. |
| [PartitionSign](lean/PartitionSign.lean), [SignBarrier](lean/SignBarrier.lean), [MinorBarrier](lean/MinorBarrier.lean) | Patching, deletion, and exponential size bounds given one-site entropy inequalities. The general sign bound uses ambient size and sign invariance. The independent-target version uses target size and proves mode invariance. |
| [Winding](lean/Winding.lean), [CountingGap](lean/CountingGap.lean), [PolynomialScale](lean/PolynomialScale.lean) | The full finite-list discrepancy inequality, the common restriction estimate given interlacing, and the explicit upper bound at log N ≤ p log k given power matching, range, interlacing and sign invariance. |
| [CubeBounds](lean/CubeBounds.lean) | The scalar folded-cube witnesses with small-set agreement, ceiling and gap. |

The Gaussian operator interpretation, including the Born probabilities, is external. The general reduction to matched moments, symplectic interlacing and entropy inequalities are inputs to the formal estimates. The proof of two-setting insufficiency, the connected arbitrary-E construction, the growth estimate, general shear cycle arguments, the ring asymptotic, the block-cube separator and the rank counterexample are on paper. Section 7 details the division. The Lean files give the precise statements and assumptions.

## Reproduction

From the extracted root, with elan, Git and access to the pinned dependencies, run

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean ../ProjectReplay.lean
```

The supplied log uses direct Lean compilation in dependency order in a dedicated output directory with Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 and its dependencies prebuilt. The Lake commands give a portable rebuild route. Replay checks the project declarations against trusted imports. Third-party dependencies and compiled objects are excluded.

From the extracted root, run `python3 checks.py` with Python 3.10 or later for exact small-instance checks and a floating-point comparison for the rings. Run `tectonic photons.tex` to rebuild the manuscript or `shasum -a 256 -c SHA256SUMS` to verify the files.

This preprint has not been peer reviewed. Priority has not been established. OpenAI Codex assisted with mathematics, formalization, checks and writing.
