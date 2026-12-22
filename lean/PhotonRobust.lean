import PhotonRisk

/-!
# Robust adaptive count lower bounds

The two experiments may have different count laws at every round, memory
state and query. Each is within TV distance δ of its own ideal law. A bound
on common probability mass multiplies under adaptive sampling. This gives
the stronger error probability (1−2δ)₊^T / 2 and the linear bound 1/2−Tδ.
The two target values may also move by η times the number of sites.
-/
noncomputable section
namespace SpectralGap.Photon
open GaussianLoops.Tilt
open scoped ENNReal

variable {α β V Q H : Type} {k D : ℕ}

/-- Probability of an event, for discrete laws. -/
def mass (p : PMF α) (s : Set α) : ℝ≥0∞ := ∑' x, s.indicator (fun a => p a) x

/-- The event definition of total variation distance at most δ. -/
def WithinTV (p q : PMF α) (δ : ℝ) : Prop :=
  ∀ s : Set α, mass p s ≤ mass q s + ENNReal.ofReal δ ∧
    mass q s ≤ mass p s + ENNReal.ofReal δ

/-- Total common mass of two discrete distributions. -/
def overlap (p q : PMF α) : ℝ≥0∞ := ∑' x, min (p x) (q x)

theorem overlap_refl (p : PMF α) : overlap p p = 1 := by
  simp only [overlap,min_self,p.tsum_coe]

private lemma split_mass (p : PMF α) (s : Set α) : mass p s + mass p sᶜ = 1 := by
  rw [mass,mass,← ENNReal.tsum_add,← p.tsum_coe]
  apply tsum_congr
  intro a
  by_cases h : a ∈ s <;> simp [Set.indicator,h]

theorem overlap_of_tv {p q ideal : PMF α} {δ : ℝ} (hd : 0 ≤ δ)
    (hp : WithinTV p ideal δ) (hq : WithinTV q ideal δ) :
    ENNReal.ofReal (1-2*δ) ≤ overlap p q := by
  let s := {a | q a ≤ p a}
  have he : overlap p q = mass q s + mass p sᶜ := by
    rw [overlap,mass,mass,← ENNReal.tsum_add]
    apply tsum_congr
    intro a
    by_cases h : q a ≤ p a
    · simp [s,h]
    · simp [s,h,min_eq_left (le_of_not_ge h)]
  have h : mass p s ≤ mass q s + (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
    rw [← add_assoc]
    exact (hp s).1.trans (add_le_add_left (hq s).2 _)
  rw [he, two_mul, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_add hd hd,
    ENNReal.ofReal_one, tsub_le_iff_right, ← split_mass p s, add_right_comm (mass q s)]
  exact add_le_add_left h _

/-- A conditional common-mass bound multiplies by that of the input laws.
The kernels need only be compared where their inputs are the same. -/
theorem overlap_bind (p q : PMF α) (f g : α → PMF β) {b : ℝ≥0∞}
    (h : ∀ x, b ≤ overlap (f x) (g x)) :
    overlap p q * b ≤ overlap (p.bind f) (q.bind g) := by
  calc
    _ = ∑' x, min (p x) (q x) * b := by rw [ENNReal.tsum_mul_right,overlap]
    _ ≤ ∑' x, min (p x) (q x) * overlap (f x) (g x) :=
      ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le
    _ = ∑' y, ∑' x, min (p x) (q x) * min (f x y) (g x y) := by
      rw [ENNReal.tsum_comm (f := fun y x => min (p x) (q x) * min (f x y) (g x y))]
      simp only [overlap, ENNReal.tsum_mul_left]
    _ ≤ _ := by
      unfold overlap
      apply ENNReal.tsum_le_tsum
      intro y
      rw [PMF.bind_apply,PMF.bind_apply]
      apply le_min
      · exact ENNReal.tsum_le_tsum fun x => mul_le_mul (min_le_left _ _) (min_le_left _ _) bot_le bot_le
      · exact ENNReal.tsum_le_tsum fun x => mul_le_mul (min_le_right _ _) (min_le_right _ _) bot_le bot_le

theorem overlap_postprocess (p q : PMF α) (f : α → PMF β) :
    overlap p q ≤ overlap (p.bind f) (q.bind f) := by
  simpa only [mul_one] using overlap_bind p q f f (b := 1) (fun x => (overlap_refl _).ge)

variable {M : Menu V Q k}

/-- History dependence of the count law is permitted, in addition to the
common stochastic update in the strategy. -/
abbrev Conditional (M : Menu V Q k) (H : Type) := ℕ → H → M.Law

def Strategy.perturbed (A : Strategy M H) (F : Conditional M H) : ℕ → PMF H
  | 0 => A.initial
  | n+1 => (A.perturbed F n).bind fun h =>
      (A.ask n h).bind fun q => (F n h q).bind (A.update n h q)

theorem Strategy.perturbed_const (A : Strategy M H) (L : M.Law) (n : ℕ) :
    A.perturbed (fun _ _ => L) n = A.run L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Strategy.perturbed,ih,Strategy.run]

def Controlled (F : Conditional M H) (L : M.Law) (δ : ℝ) (T : ℕ) : Prop :=
  ∀ t, t < T → ∀ h q, WithinTV (F t h q) (L q) δ

theorem Strategy.common_mass (A : Strategy M H) (F G : Conditional M H)
    {L : M.Law} {δ : ℝ} (hd : 0 ≤ δ) {T : ℕ}
    (hf : Controlled F L δ T) (hg : Controlled G L δ T) :
    (ENNReal.ofReal (1-2*δ))^T ≤ overlap (A.perturbed F T) (A.perturbed G T) := by
  induction T with
  | zero => rw [Strategy.perturbed,Strategy.perturbed,overlap_refl,pow_zero]
  | succ T ih =>
    have prev := ih (fun t ht => hf t (by omega)) (fun t ht => hg t (by omega))
    rw [pow_succ,Strategy.perturbed,Strategy.perturbed]
    refine (mul_le_mul_of_nonneg_right prev bot_le).trans (overlap_bind _ _ _ _ ?_)
    intro h
    have cond (q : Q) : ENNReal.ofReal (1-2*δ) ≤
        overlap ((F T h q).bind (A.update T h q)) ((G T h q).bind (A.update T h q)) :=
      (overlap_of_tv hd (hf T (by omega) h q) (hg T (by omega) h q)).trans
        (overlap_postprocess _ _ _)
    simpa only [overlap_refl,one_mul] using overlap_bind (A.ask T h) (A.ask T h)
      (fun q => (F T h q).bind (A.update T h q))
      (fun q => (G T h q).bind (A.update T h q)) cond

private lemma half_bound {x y z : ℝ≥0∞} (h : x+x ≤ y+z) : x ≤ max y z := by
  by_contra! hn
  exact (ENNReal.add_lt_add ((le_max_left _ _).trans_lt hn)
    ((le_max_right _ _).trans_lt hn)).not_ge h

theorem robust_two_point {s t d : ℝ} (hd : 0 ≤ d) (hgap : d+d ≤ s-t)
    {p q : PMF ℝ} {b : ℝ≥0∞} (hc : b ≤ overlap p q) :
    b * ENNReal.ofReal d ≤ max (risk p s) (risk q t) ∧
    b * ENNReal.ofReal (1/2) ≤ max (miss p s d) (miss q t d) := by
  have tri (x : ℝ) : d+d ≤ |s-x| + |t-x| := by
    have h := abs_sub_le s x t
    rw [abs_sub_comm x t] at h
    exact hgap.trans ((le_abs_self _).trans h)
  constructor
  · apply half_bound
    rw [← mul_add,← ENNReal.ofReal_add hd hd]
    refine (mul_le_mul_of_nonneg_right hc bot_le).trans ?_
    rw [overlap,← ENNReal.tsum_mul_right,risk,risk,← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro x
    refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (tri x)) bot_le).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) bot_le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) bot_le)
  · apply half_bound
    rw [← mul_add,← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      show (1:ℝ)/2+1/2 = 1 by norm_num,ENNReal.ofReal_one,mul_one]
    refine hc.trans ?_
    rw [overlap,miss,miss,← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hs : d ≤ |s-x|
    · rw [ite_eq_left hs]
      exact (min_le_left _ _).trans le_self_add
    have ht : d ≤ |t-x| := by linarith [tri x]
    rw [ite_eq_right hs,zero_add,ite_eq_left ht]
    exact min_le_right _ _

theorem linear_relaxation (δ : ℝ) (T : ℕ) :
    ENNReal.ofReal (1/2 - T*δ) ≤ (ENNReal.ofReal (1-2*δ))^T * ENNReal.ofReal (1/2) := by
  let a := max (1-2*δ) 0
  have ha : 0 ≤ a := le_max_right _ _
  have h : 1/2 - (T:ℝ)*δ ≤ a^T * (1/2) := by
    have h₁ := one_add_mul_le_pow (a := a-1) (by linarith) T
    rw [show 1+(a-1) = a by ring] at h₁
    have h₂ : 1-2*δ ≤ a := le_max_left _ _
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg T : (0:ℝ) ≤ T)]
  have he : ENNReal.ofReal a = ENNReal.ofReal (1-2*δ) := by
    simp only [a, ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_eq_left bot_le
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ha,he])

/-- The guaranteed per-site radius drops by the allowed per-site movement η
of each target. -/
def robustRadius (D : ℕ) (η : ℝ) := (3/40 - η) * (Fintype.card (Sites D) : ℝ)

variable {P N : Matrix (Sites D) (Sites D) ℝ} {T : Menu (Sites D) Q k} {L R : T.Law}

theorem Witness.robust (w : Witness k P N)
    (hl : Realizes P T L) (hr : Realizes N T R)
    (A : Strategy T H) (F G : Conditional T H) {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ}
    (hf : Controlled F L δ n) (hg : Controlled G R δ n)
    (estimate : H → PMF ℝ) {η : ℝ} (hη : η ≤ 3/40)
    (f : ℝ → ℝ) (htype : f = thermal ∨ f = (fun y => Real.log y/2))
    {s t : ℝ}
    (hs : |s - entropy P f| ≤ η * (Fintype.card (Sites D) : ℝ))
    (ht : |t - entropy N f| ≤ η * (Fintype.card (Sites D) : ℝ)) :
    let p := (A.perturbed F n).bind estimate
    let q := (A.perturbed G n).bind estimate
    let d := robustRadius D η
    let b := (ENNReal.ofReal (1-2*δ))^n
    b * ENNReal.ofReal d ≤ max (risk p s) (risk q t) ∧
    b * ENNReal.ofReal (1/2) ≤ max (miss p s d) (miss q t d) ∧
    ENNReal.ofReal (1/2 - n*δ) ≤ max (miss p s d) (miss q t d) := by
  have eq : R = L := law_eq w.local_switch hr hl
  rw [eq] at hg
  have hm := (A.common_mass F G hd hf hg).trans (overlap_postprocess _ _ estimate)
  have h0 : 0 ≤ robustRadius D η := mul_nonneg (sub_nonneg.mpr hη) (Nat.cast_nonneg _)
  have hi : 3 * (Fintype.card (Sites D) : ℝ) / 20 ≤ entropy P f - entropy N f := by
    rcases htype with rfl | rfl
    · exact w.thermal_gap
    · exact w.renyi_gap
  have hgap : robustRadius D η + robustRadius D η ≤ s-t := by
    unfold robustRadius
    linarith [(abs_le.mp hs).1,(abs_le.mp ht).2]
  obtain ⟨h₁,h₂⟩ := robust_two_point h0 hgap hm
  exact ⟨h₁,h₂,(linear_relaxation δ n).trans h₂⟩

end SpectralGap.Photon
end

#print axioms SpectralGap.Photon.overlap_of_tv
#print axioms SpectralGap.Photon.Strategy.common_mass
#print axioms SpectralGap.Photon.Witness.robust
