import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# One-site determinant linearization

Expand in the two affected rows. Alternation leaves a single quadratic
term, proportional to the determinant of the inserted two-by-two block.
The background matrix can be singular or nonsymmetric.
-/

noncomputable section
namespace SpectralGap.BlockDet
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def addBlock (M : Matrix ι ι ℝ) (i j : ι) (a b c : ℝ) :=
  M + Matrix.single i i a + Matrix.single i j b + Matrix.single j i b + Matrix.single j j c

theorem block_det (M : Matrix ι ι ℝ) (i j : ι) (hij : i ≠ j) :
    ∃ r p q s u : ℝ, ∀ a b c : ℝ, (addBlock M i j a b c).det =
      r + p*a + q*b + s*c + u*(a*c-b^2) := by
  let x : ι → ℝ := Pi.single i 1
  let y : ι → ℝ := Pi.single j 1
  let F (v w : ι → ℝ) := ((M.updateRow i v).updateRow j w).det
  have hl (v w : ι → ℝ) (a b : ℝ) :
      F (v + a • x + b • y) w = F v w + a * F x w + b * F y w := by
    simp only [F, Matrix.updateRow_comm M hij, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hr (v w : ι → ℝ) (a b : ℝ) :
      F v (w + a • x + b • y) = F v w + a * F v x + b * F v y := by
    simp only [F, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hz (v : ι → ℝ) : F v v = 0 := by
    apply Matrix.det_zero_of_row_eq hij
    rw [Matrix.updateRow_ne hij,Matrix.updateRow_self,Matrix.updateRow_self]
  have hs : F y x = -(F x y) := by
    have he := hz (x+y)
    unfold F at he
    rw [Matrix.det_updateRow_add,Matrix.updateRow_comm M hij,
      Matrix.updateRow_comm M hij,Matrix.det_updateRow_add,Matrix.det_updateRow_add] at he
    simp only [Matrix.updateRow_comm M hij.symm] at he
    change (F x x + F y x) + (F x y + F y y) = 0 at he
    rw [hz,hz,zero_add,add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  refine ⟨F (M i) (M j), F x (M j), F y (M j) + F (M i) x, F (M i) y, F x y, ?_⟩
  intro a b c
  have he : addBlock M i j a b c =
      (M.updateRow i (M i + a • x + b • y)).updateRow j (M j + b • x + c • y) := by
    ext k l
    by_cases hi : k = i
    · subst k
      simp [addBlock, Matrix.single_apply, Matrix.updateRow_apply, x, y, hij, hij.symm,
        Pi.single_apply, (show i=l ↔ l=i from eq_comm), (show j=l ↔ l=j from eq_comm)]
    by_cases hj : k = j
    · subst k
      simp [addBlock, Matrix.single_apply, Matrix.updateRow_apply, x, y, hij,
        Pi.single_apply, (show i=l ↔ l=i from eq_comm), (show j=l ↔ l=j from eq_comm)]
    simp [addBlock, Matrix.updateRow_apply, hi, hj, Ne.symm hi, Ne.symm hj]
  rw [he]
  change F (M i + a • x + b • y) (M j + b • x + c • y) = _
  rw [hl,hr,hr,hr,hz,hz,hs]
  ring

end SpectralGap.BlockDet
end
#print axioms SpectralGap.BlockDet.block_det
