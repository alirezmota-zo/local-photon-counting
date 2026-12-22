import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Principal minors determine a real symmetric matrix up to site signs

Eliminate one index by a polynomial rank-one update. The remaining
principal minors are determined for every value of the parameter. Among
the finitely many possible sign choices one occurs twice. The constant
and linear terms then recover the original block and the outer product
of the removed row. No nonsingularity assumptions are required.
-/

noncomputable section
namespace SpectralGap.Minors

open Matrix Finset
variable {ι : Type*} [DecidableEq ι]

def principal (A : Matrix ι ι ℝ) (s : Finset ι) :=
  (A.submatrix (Subtype.val : ↥s → ι) Subtype.val).det

@[simp] theorem principal_singleton (A : Matrix ι ι ℝ) (i : ι) :
    principal A {i} = A i i := by
  unfold principal
  rw [Matrix.det_unique]
  have he : (default : ↥({i} : Finset ι)).val = i := mem_singleton.mp (Subtype.property _)
  rw [Matrix.submatrix_apply,he]

/-- Replacing the first row by a linear combination makes the pivot one. -/
private theorem pivot_formula {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a t : ℝ) (B : Matrix Unit κ ℝ) (C : Matrix κ Unit ℝ) (D : Matrix κ κ ℝ) :
    (D - C * (t • B)).det =
      t * (fromBlocks (Matrix.of fun _ _ : Unit => a) B C D).det + (1-t*a)*D.det := by
  let M := fromBlocks (Matrix.of fun _ _ : Unit => a) B C D
  let i : Unit ⊕ κ := Sum.inl ()
  let r : Unit ⊕ κ → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have he : fromBlocks 1 (t • B) C D = M.updateRow i (t • M i + (1-t*a) • r) := by
    ext x y
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;>
      simp [M,i,r,Matrix.updateRow_apply]
  have hr : M.updateRow i r = fromBlocks 1 0 C D := by
    ext x y
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;>
      simp [M,i,r,Matrix.updateRow_apply]
  rw [← Matrix.det_fromBlocks_one₁₁,he,Matrix.det_updateRow_add,
    Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,
    hr,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]

private def border {i : ι} {s : Finset ι} (hi : i ∉ s) :
    (Unit ⊕ ↥s) ≃ ↥(insert i s : Finset ι) := by
  let f : Unit ⊕ ↥s → ↥(insert i s : Finset ι) :=
    Sum.elim (fun _ => ⟨i,mem_insert_self _ _⟩)
      (fun x => ⟨x.val,mem_insert_of_mem x.property⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · rfl
    · have h' : i = y.val := congrArg Subtype.val h
      exact False.elim (hi (h' ▸ y.property))
    · have h' : x.val = i := congrArg Subtype.val h
      exact False.elim (hi (h' ▸ x.property))
    · have h' : x.val = y.val := congrArg (fun z : ↥(insert i s : Finset ι) => z.val) h
      exact congrArg Sum.inr (Subtype.ext h')
  · rintro ⟨x,hx⟩
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr ⟨x,h⟩,rfl⟩

def step (A : Matrix ι ι ℝ) (i : ι) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y => A x y - t * (A x i * A i y)

omit [DecidableEq ι] in
theorem step_symm {A : Matrix ι ι ℝ} (ha : A.IsSymm) (i : ι) (t : ℝ) :
    (step A i t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  simp only [step,Matrix.of_apply]
  rw [ha.apply x y,ha.apply i y,ha.apply x i,mul_comm (A i y)]

theorem principal_step (A : Matrix ι ι ℝ) {i : ι} {s : Finset ι} (hi : i ∉ s) (t : ℝ) :
    principal (step A i t) s =
      t * principal A (insert i s) + (1-t*A i i) * principal A s := by
  let B : Matrix Unit ↥s ℝ := Matrix.of fun _ y => A i y.val
  let C : Matrix ↥s Unit ℝ := Matrix.of fun x _ => A x.val i
  let D : Matrix ↥s ↥s ℝ := A.submatrix (Subtype.val : ↥s → ι) Subtype.val
  have h : principal A (insert i s) =
      (fromBlocks (Matrix.of fun _ _ : Unit => A i i) B C D).det := by
    unfold principal
    rw [← Matrix.det_submatrix_equiv_self (border hi)]
    congr 1
    ext x y
    cases x <;> cases y <;> rfl
  have he : (step A i t).submatrix (Subtype.val : ↥s → ι) Subtype.val = D-C*(t • B) := by
    ext x y
    simp [step,Matrix.mul_apply,D,C,B]
    ring
  rw [h]
  unfold principal
  rw [he]
  exact pivot_formula _ _ _ _ _

/- Matching outer products determine a single common sign. -/
omit [DecidableEq ι] in
private theorem outer_sign (s : Finset ι) (u v : ι → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, u x * u y = v x * v y) :
    ∃ a : ℝ, a*a = 1 ∧ ∀ x ∈ s, u x = a * v x := by
  by_cases hz : ∀ i ∈ s, v i = 0
  · refine ⟨1,one_mul _,fun x hx => ?_⟩
    have hh := h x hx x hx
    rw [hz x hx,mul_zero] at hh
    rw [hz x hx,mul_zero]
    exact (mul_eq_zero.mp hh).elim id id
  push Not at hz
  obtain ⟨i,hi,hv⟩ := hz
  have hi' : u i ^ 2 = v i ^ 2 := by simpa [sq] using h i hi i hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi' with he|he
  · refine ⟨1,one_mul _,fun x hx => ?_⟩
    have hh := h x hx i hi
    rw [he] at hh
    rw [one_mul]
    exact mul_right_cancel₀ hv hh
  · refine ⟨-1,by simp,fun x hx => ?_⟩
    have hh := h x hx i hi
    rw [he,mul_neg] at hh
    apply mul_right_cancel₀ hv
    rw [neg_one_mul,neg_mul]
    linear_combination -hh

/- The group of signs on a finite set is finite even if the ambient
index type is infinite. -/
omit [DecidableEq ι] in
private theorem repeated_signs (s : Finset ι) (d : ℝ → ι → ℝ)
    (hd : ∀ t i, d t i * d t i = 1) :
    ∃ t u : ℝ, t ≠ u ∧ ∀ i ∈ s, d t i = d u i := by
  classical
  let code : ℝ → ↥s → Bool := fun t i => decide (d t i.val = 1)
  obtain ⟨t,u,ht,he⟩ := Finite.exists_ne_map_eq_of_infinite code
  refine ⟨t,u,ht,fun i hi => ?_⟩
  have h := congrFun he ⟨i,hi⟩
  rcases mul_self_eq_one_iff.mp (hd t i) with a|a <;>
    rcases mul_self_eq_one_iff.mp (hd u i) with b|b <;>
    simp [code,a,b] at h ⊢ <;> first | exact h | exact h.symm

private theorem affine_parts {x y v w a b t u : ℝ} (ht : t ≠ u)
    (he : x - t * v = a * (y - t * w) * b)
    (hf : x - u * v = a * (y - u * w) * b) :
    x = a*y*b ∧ v = a*w*b := by
  have hv : v = a*w*b := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (t-u)*(v-a*w*b) = 0 by
      linear_combination hf - he)).resolve_left (sub_ne_zero.mpr ht)
  exact ⟨by rw [hv] at he; linear_combination he, hv⟩

/-- Real symmetric principal-minor equivalence on an arbitrary named set. -/
theorem principal_signs (s : Finset ι) {A B : Matrix ι ι ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm)
    (h : ∀ u ⊆ s, principal A u = principal B u) :
    ∃ d : ι → ℝ, (∀ i, d i * d i = 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, A i j = d i * B i j * d j := by
  induction s using Finset.induction_on generalizing A B with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert i s hi ih =>
    have he : A i i = B i i := by
      simpa using h {i} (by simp)
    have hu (t : ℝ) (u : Finset ι) (hu : u ⊆ s) :
        principal (step A i t) u = principal (step B i t) u := by
      have hn : i ∉ u := fun hiu => hi (hu hiu)
      rw [principal_step A hn,principal_step B hn,he,
        h (insert i u) (insert_subset_insert i hu),h u (hu.trans (subset_insert i s))]
    choose d hd H using fun t => ih (step_symm ha i t) (step_symm hb i t) (hu t)
    obtain ⟨t,u,ht,hs⟩ := repeated_signs s d hd
    have pair (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
        A x y = d t x * B x y * d t y ∧
        A x i * A i y = d t x * (B x i * B i y) * d t y := by
      have hh := H u x hx y hy
      rw [← hs x hx,← hs y hy] at hh
      exact affine_parts ht (H t x hx y hy) hh
    have outer (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
        A i x * A i y = (d t x * B i x) * (d t y * B i y) := by
      rw [← ha.apply i x, (pair x hx y hy).2, hb.apply i x]
      ring
    obtain ⟨a,ha',hrow⟩ := outer_sign s (A i) (fun x => d t x * B i x) outer
    let e := Function.update (d t) i a
    have ei : e i = a := Function.update_self _ _ _
    have ex (x) (hx : x ∈ s) : e x = d t x :=
      Function.update_of_ne (fun h : x = i => hi (h ▸ hx)) _ _
    have row (x) (hx : x ∈ s) : A i x = e i * B i x * e x := by
      rw [ei, ex x hx,hrow x hx]
      ring
    refine ⟨e,?_,?_⟩
    · intro x
      by_cases h : x = i
      · rw [h,ei,ha']
      rw [show e x = d t x from Function.update_of_ne h _ _,hd]
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl|hx1 <;> rcases mem_insert.mp hy with rfl|hy1
      · rw [ei,he,mul_right_comm,ha',one_mul]
      · exact row _ hy1
      · rw [ha.apply _ _,row _ hx1,hb.apply _ _]
        ring
      · rw [ex _ hx1,ex _ hy1]
        exact (pair _ hx1 _ hy1).1

theorem principal_signs_iff (s : Finset ι) {A B : Matrix ι ι ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm) :
    (∀ u ⊆ s, principal A u = principal B u) ↔
      ∃ d : ι → ℝ, (∀ i, d i * d i = 1) ∧
        ∀ i ∈ s, ∀ j ∈ s, A i j = d i * B i j * d j := by
  refine ⟨principal_signs s ha hb,?_⟩
  rintro ⟨d,hd,h⟩ u hu
  let D := diagonal (fun i : ↥u => d i.val)
  have he : A.submatrix (Subtype.val : ↥u → ι) Subtype.val =
      D * B.submatrix Subtype.val Subtype.val * D := by
    ext i j
    unfold D
    rw [mul_diagonal,diagonal_mul]
    exact h _ (hu i.property) _ (hu j.property)
  have hD : D*D = 1 := by simp [D,diagonal_mul_diagonal,hd]
  have hi := congrArg Matrix.det hD
  rw [Matrix.det_mul,Matrix.det_one] at hi
  unfold principal
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm D.det,hi,one_mul]

/-- Global matrix form. -/
theorem principal_diagonal [Fintype ι] {A B : Matrix ι ι ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm)
    (h : ∀ u : Finset ι, principal A u = principal B u) :
    ∃ d : ι → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ A = diagonal d * B * diagonal d := by
  obtain ⟨d,hd,H⟩ := principal_signs univ ha hb (fun u _ => h u)
  refine ⟨d,fun i => mul_self_eq_one_iff.mp (hd i),?_⟩
  ext i j
  rw [mul_diagonal,diagonal_mul]
  exact H i (mem_univ _) j (mem_univ _)

end SpectralGap.Minors
end

#print axioms SpectralGap.Minors.principal_step
#print axioms SpectralGap.Minors.principal_signs
#print axioms SpectralGap.Minors.principal_signs_iff
#print axioms SpectralGap.Minors.principal_diagonal
