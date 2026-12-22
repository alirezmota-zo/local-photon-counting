import PhotonPair
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Adaptive local photon counting and two-point risk

A query uses one fresh copy. It chooses a named set of at most k sites and
optional centered single-site Gaussian optics. Realization of the determinant
formula by a normalized count law is explicitly a hypothesis. The discrete
experiment may use fresh randomization when selecting the query and when
updating its memory from the counts. This permits noisy detectors, postprocessing
and adaptive feedback. The memory can include the entire transcript.
-/
noncomputable section
namespace SpectralGap.Photon
open GaussianLoops.Tilt
open scoped ENNReal

variable {V Q H : Type} {k D : ℕ}

/-- An arbitrary menu of local settings. Channel parameters must be chosen
so that the stated physical laws exist. -/
structure Menu (V Q : Type) (k : ℕ) where
  sites : Q → Finset V
  small : ∀ q, (sites q).card ≤ k
  optics : ∀ q, Option (LocalOptics ↥(sites q))

abbrev Menu.Out (M : Menu V Q k) (q : Q) := ↥(M.sites q) → ℕ
abbrev Menu.Law (M : Menu V Q k) := ∀ q, PMF (M.Out q)

variable {M : Menu V Q k}

/-- The one-copy physical input is separated from the experimental protocol. -/
def Realizes [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (M : Menu V Q k)
    (L : M.Law) : Prop :=
  ∀ q n, L q n = ENNReal.ofReal (counts
    (match M.optics q with
      | none => covariance A (M.sites q)
      | some O => O.apply (covariance A (M.sites q))) n)

theorem law_eq [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (h : ∀ S : Finset V, S.card ≤ k → Switch A B S) {L R : M.Law}
    (hl : Realizes A M L) (hr : Realizes B M R) : L = R := by
  funext q
  apply PMF.ext
  intro n
  rw [hl,hr]
  have hs := h _ (M.small q)
  cases M.optics q with
  | none => simp only [hs.counts_eq]
  | some O => simp only [hs.optical_counts_eq O]

structure Strategy (M : Menu V Q k) (H : Type) where
  initial : PMF H
  ask : ℕ → H → PMF Q
  update : ℕ → H → (q : Q) → M.Out q → PMF H

/-- The law of the complete memory after a prescribed number of shots. -/
def Strategy.run (A : Strategy M H) (L : M.Law) : ℕ → PMF H
  | 0 => A.initial
  | n+1 => (A.run L n).bind fun h =>
      (A.ask n h).bind fun q => (L q).bind (A.update n h q)

def Strategy.report (A : Strategy M H) (L : M.Law) (n : ℕ) (estimate : H → PMF ℝ) : PMF ℝ :=
  (A.run L n).bind estimate

/-- Expected absolute error, allowing infinite risk. -/
def risk (p : PMF ℝ) (t : ℝ) : ℝ≥0∞ := ∑' x, p x * ENNReal.ofReal |t-x|

/-- Probability of absolute error at least d. -/
def miss (p : PMF ℝ) (t d : ℝ) : ℝ≥0∞ := ∑' x, if d ≤ |t-x| then p x else 0

private lemma max_half {x y : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (h : ENNReal.ofReal (t+t) ≤ x+y) : ENNReal.ofReal t ≤ max x y := by
  rw [ENNReal.ofReal_add ht ht] at h
  by_contra! hn
  exact (ENNReal.add_lt_add ((le_max_left _ _).trans_lt hn)
    ((le_max_right _ _).trans_lt hn)).not_ge h

/-- The two-point lower bounds do not assume a finite first moment. -/
theorem two_point {s t d : ℝ} (hd : 0 ≤ d) (hgap : d+d ≤ s-t) (p : PMF ℝ) :
    ENNReal.ofReal d ≤ max (risk p s) (risk p t) ∧
    ENNReal.ofReal (1/2) ≤ max (miss p s d) (miss p t d) := by
  have tri (x : ℝ) : d+d ≤ |s-x| + |t-x| := by
    have h := abs_sub_le s x t
    rw [abs_sub_comm x t] at h
    exact hgap.trans ((le_abs_self _).trans h)
  constructor
  · apply max_half hd
    calc
      _ = ∑' x, p x * ENNReal.ofReal (d+d) := by rw [ENNReal.tsum_mul_right,p.tsum_coe,one_mul]
      _ ≤ ∑' x, (p x * ENNReal.ofReal |s-x| + p x * ENNReal.ofReal |t-x|) := by
        apply ENNReal.tsum_le_tsum
        intro x
        rw [← mul_add,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (tri x)) bot_le
      _ = _ := ENNReal.tsum_add
  · apply max_half (by norm_num : (0:ℝ) ≤ 1/2)
    rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num,ENNReal.ofReal_one,← p.tsum_coe,
      miss,miss,← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hs : d ≤ |s-x|
    · simp [hs]
    have ht : d ≤ |t-x| := by linarith [tri x]
    simp [hs,ht]

variable {P N : Matrix (Sites D) (Sites D) ℝ} {T : Menu (Sites D) Q k} {L R : T.Law}

/-- Equality of memory laws, for every horizon and common feedback policy. -/
theorem Witness.adaptive (w : Witness k P N)
    (hl : Realizes P T L) (hr : Realizes N T R) (A : Strategy T H) (n : ℕ) :
    A.run L n = A.run R n := by
  rw [law_eq w.local_switch hr hl]

def entropy (X : Matrix (Sites D) (Sites D) ℝ) (f : ℝ → ℝ) :=
  ((shearModes X (leftHalf (Fin D))).map f).sum

def radius (D : ℕ) := 3 * (Fintype.card (Sites D) : ℝ) / 40

/-- Both statistical guarantees apply to the same estimator, which can be
randomized. They need not have the same least favorable member of the pair. -/
def Hard (P N : Matrix (Sites D) (Sites D) ℝ) (f : ℝ → ℝ) (p q : PMF ℝ) : Prop :=
  ENNReal.ofReal (radius D) ≤ max (risk p (entropy P f)) (risk q (entropy N f)) ∧
  ENNReal.ofReal (1/2) ≤ max (miss p (entropy P f) (radius D)) (miss q (entropy N f) (radius D))

theorem Witness.bounds (w : Witness k P N)
    (hl : Realizes P T L) (hr : Realizes N T R) (A : Strategy T H) (n : ℕ)
    (estimate : H → PMF ℝ) :
    let p := A.report L n estimate
    let q := A.report R n estimate
    Hard P N thermal p q ∧ Hard P N (fun y => Real.log y / 2) p q := by
  have eq : A.report L n estimate = A.report R n estimate := by
    rw [Strategy.report,Strategy.report,w.adaptive hl hr A n]
  have aux (f : ℝ → ℝ) (hg : 3 * (Fintype.card (Sites D) : ℝ) / 20 ≤ gapOnHalf P N f) :
      Hard P N f (A.report L n estimate) (A.report R n estimate) := by
    rw [eq]
    apply two_point (by unfold radius; positivity)
    change radius D + radius D ≤ gapOnHalf P N f
    unfold radius
    linarith
  exact ⟨aux _ w.thermal_gap,aux _ w.renyi_gap⟩

/-- Unconditional existence of the matrix pair. The risk statement quantifies
over all normalized count laws realizing the centered Gaussian formula. -/
theorem operational_cutoff (k : ℕ) :
    ∃ (D : ℕ) (P N : Matrix (Sites D) (Sites D) ℝ), Witness k P N ∧
      ∀ (Q H : Type) (T : Menu (Sites D) Q k) (L R : T.Law),
      Realizes P T L → Realizes N T R → ∀ (A : Strategy T H) (n : ℕ),
      A.run L n = A.run R n ∧
      ∀ estimate : H → PMF ℝ,
        let p := A.report L n estimate
        let q := A.report R n estimate
        Hard P N thermal p q ∧ Hard P N (fun y => Real.log y / 2) p q := by
  obtain ⟨D,P,N,w⟩ := photon_cutoff k
  exact ⟨D,P,N,w,fun _ _ _ _ _ hl hr A n => ⟨w.adaptive hl hr A n,w.bounds hl hr A n⟩⟩

end SpectralGap.Photon
end

#print axioms SpectralGap.Photon.law_eq
#print axioms SpectralGap.Photon.two_point
#print axioms SpectralGap.Photon.operational_cutoff
