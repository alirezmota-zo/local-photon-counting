import ShearModes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Local sign switching and Gaussian photon weights

We use twice the symmetrized covariance and order each quadrature pair as
position (false), momentum (true). The finite-dimensional model takes the
centered Gaussian photon generating determinant as its starting formula.
The identification of its Taylor coefficients with Born probabilities
is a physical input. No smoothness or positivity is needed for invariance.
-/
noncomputable section
namespace SpectralGap.Photon
open Finset Matrix

variable {V C : Type*} [Fintype V] [DecidableEq V]

/-- Both principal blocks transform by the same signs. -/
def Switch (A B : Matrix V V ℝ) (S : Finset V) : Prop :=
  ∃ d : V → ℝ, (∀ i, d i * d i = 1) ∧ ∀ i ∈ S, ∀ j ∈ S,
    A i j = d i * B i j * d j ∧ (A^2) i j = d i * (B^2) i j * d j

theorem Switch.modes {A B : Matrix V V ℝ} {S : Finset V} (h : Switch A B S) :
    shearModes A S = shearModes B S := by
  obtain ⟨d,hd,he⟩ := h
  rw [shearModes,shearModes,switch_charpoly S _ _ d hd he]

omit [Fintype V] [DecidableEq V] in
private lemma nonzero_block (M : Matrix V V ℝ) (i j : V ⊕ V)
    (he : doubleShear M i j ≠ 0) :
    M (Sum.elim id id i) (Sum.elim id id j) ≠ 0 := by
  cases i <;> cases j <;> simp [doubleShear] at he ⊢ <;> exact he

theorem double_local_switch {h : V → C → ℤ} {k : ℕ}
    (good : ∀ i : V, ∃ c, 2*(k : ℤ)+2 < |h i c|)
    (P Q : Matrix V V ℝ)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1)
    (s : Finset (V ⊕ V)) (hs : s.card ≤ k) :
    Switch (doubleShear (P-Q)) (doubleShear (P+Q)) s := by
  have hm : doubleShear (P-Q) = doubleShear P - doubleShear Q := by
    ext i j
    cases i <;> cases j <;> simp [doubleShear]
  have hp : doubleShear (P+Q) = doubleShear P + doubleShear Q := by
    ext i j
    cases i <;> cases j <;> simp [doubleShear]
  rw [hm,hp]
  apply local_switch (h := fun i => h (Sum.elim id id i)) s _ _ _
    (fun i j hij => hP _ _ (nonzero_block P i j hij))
    (fun i j hij => hQ _ _ (nonzero_block Q i j hij))
  intro i _
  obtain ⟨c,hc⟩ := good (Sum.elim id id i)
  exact ⟨c, by omega⟩

abbrev Cov (ι : Type*) := Matrix (Bool × ι) (Bool × ι) ℝ

/-- Principal covariance of a symmetric shear, including the outside paths
in the momentum block. -/
def covariance (A : Matrix V V ℝ) (S : Finset V) : Cov ↥S :=
  Matrix.of fun i j =>
  let x := i.2.val
  let y := j.2.val
  match i.1,j.1 with
  | false,false => if x = y then 1 else 0
  | true,true => (if x = y then 1 else 0) + (A^2) x y
  | _,_ => A x y

variable {ι : Type*}

def PhaseRelated (X Y : Cov ι) : Prop :=
  ∃ d : ι → ℝ, (∀ i, d i * d i = 1) ∧ ∀ i j, X i j = d i.2 * Y i j * d j.2

private lemma delta_sign [DecidableEq ι] (d : ι → ℝ) (hd : ∀ i, d i * d i = 1)
    (i j : ι) (c : ℝ) :
    (if i=j then c else 0) = d i * (if i=j then c else 0) * d j := by
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    rw [mul_right_comm, hd, one_mul]
  simp [h]

theorem Switch.cov {A B : Matrix V V ℝ} {S : Finset V} (h : Switch A B S) :
    PhaseRelated (covariance A S) (covariance B S) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨fun i => d i.val, fun i => hd _, ?_⟩
  rintro ⟨a,x⟩ ⟨b,y⟩
  obtain ⟨h₁,h₂⟩ := he x x.property y y.property
  cases a <;> cases b <;> simp only [covariance, Matrix.of_apply]
  · exact delta_sign d hd _ _ 1
  · exact h₁
  · exact h₁
  · rw [mul_add, add_mul]
    exact congrArg₂ (· + ·) (delta_sign d hd _ _ 1) h₂

/-- A separate linear map and additive covariance for each site. This admits
local loss, squeezing and other centered single-mode Gaussian channels.
Physical realizability is unnecessary for the algebraic statement. -/
structure LocalOptics (ι : Type*) where
  gain : ι → Bool → Bool → ℝ
  noise : ι → Bool → Bool → ℝ

variable [DecidableEq ι]

def LocalOptics.apply (L : LocalOptics ι) (X : Cov ι) : Cov ι :=
  Matrix.of fun i j =>
    (∑ u : Bool, ∑ v : Bool, L.gain i.2 i.1 u * X (u,i.2) (v,j.2) * L.gain j.2 j.1 v)
      + (if i.2 = j.2 then L.noise i.2 i.1 j.1 else 0)

theorem PhaseRelated.local_optics {X Y : Cov ι} (h : PhaseRelated X Y)
    (L : LocalOptics ι) : PhaseRelated (L.apply X) (L.apply Y) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd,?_⟩
  intro i j
  simp only [LocalOptics.apply,Matrix.of_apply,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ (delta_sign d hd _ _ _)
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [he]
  dsimp only
  ring

variable [Fintype ι]

/-- Generating determinant of a centered Gaussian in the vacuum-I convention. -/
def generatingMatrix (X : Cov ι) (z : ι → ℝ) : Cov ι :=
  Matrix.of fun i j => (if i = j then 1 + z j.2 else 0) + X i j * (1 - z j.2)

def generating (X : Cov ι) (z : ι → ℝ) : ℝ :=
  2 ^ Fintype.card ι / Real.sqrt (generatingMatrix X z).det

theorem PhaseRelated.generating_eq {X Y : Cov ι} (h : PhaseRelated X Y) :
    generating X = generating Y := by
  obtain ⟨d,hd,he⟩ := h
  let t : Bool × ι → ℝ := fun i => d i.2
  let D := Matrix.diagonal t
  have hh (i : Bool × ι) : t i * t i = 1 := hd _
  have hD : D*D = 1 := by simp [D,diagonal_mul_diagonal,hh]
  funext z
  have hm : generatingMatrix X z = D * generatingMatrix Y z * D := by
    ext i j
    unfold D
    rw [mul_diagonal, diagonal_mul]
    simp only [generatingMatrix,Matrix.of_apply,mul_add,add_mul]
    refine congrArg₂ (· + ·) (delta_sign t hh i j _) ?_
    rw [he]
    unfold t
    ring
  have heq := congrArg Matrix.det hD
  rw [Matrix.det_mul,Matrix.det_one] at heq
  unfold generating
  rw [hm, Matrix.det_mul, Matrix.det_mul, mul_right_comm D.det, heq,one_mul]

/-- Differentiate once for each occurrence of a site in a list. -/
def mixed : List ι → ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ
  | [], F => F
  | i::is, F => fun z => deriv (fun t : ℝ => mixed is F (Function.update z i t)) (z i)

/-- A fixed enumeration gives a canonical order of coefficient extraction. -/
def counts (X : Cov ι) (n : ι → ℕ) : ℝ :=
  let l := (List.finRange (Fintype.card ι)).flatMap fun j =>
    let i := (Fintype.equivFin ι).symm j
    List.replicate (n i) i
  mixed l (generating X) 0 / ∏ i, (n i).factorial

theorem PhaseRelated.counts_eq {X Y : Cov ι} (h : PhaseRelated X Y) : counts X = counts Y := by
  funext n
  unfold counts
  rw [h.generating_eq]

theorem Switch.counts_eq {A B : Matrix V V ℝ} {S : Finset V} (h : Switch A B S) :
    counts (covariance A S) = counts (covariance B S) := h.cov.counts_eq

theorem Switch.optical_counts_eq {A B : Matrix V V ℝ} {S : Finset V} (h : Switch A B S)
    (L : LocalOptics ↥S) :
    counts (L.apply (covariance A S)) = counts (L.apply (covariance B S)) :=
  (h.cov.local_optics L).counts_eq

end SpectralGap.Photon
end
#print axioms SpectralGap.Photon.double_local_switch
#print axioms SpectralGap.Photon.Switch.optical_counts_eq
