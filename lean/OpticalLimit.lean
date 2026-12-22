import Four
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous projections from pure one-site determinant probes

For nonzero t, a shear and a scaling transform the probe covariance
at every site to diag(t,1). The transformed determinant is continuous
at t = 0 and the limiting matrix is block upper triangular.
-/
noncomputable section
namespace SpectralGap.Optics
open Matrix Filter Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

def contracted (A : Square V) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => A (.inl i) (.inl j) + x i * A (.inr i) (.inl j) +
    x j * A (.inl i) (.inr j) + x i*x j*A (.inr i) (.inr j)

private def squeeze (x t : ℝ) (ht : t ≠ 0) : Probe where
  a := t + x^2/t
  b := -x/t
  c := 1/t
  pure := by field_simp; ring

private def left (x : V → ℝ) (t : ℝ) : Square V :=
  fromBlocks 1 (diagonal x) 0 (t • (1 : Matrix V V ℝ))

private def right (x : V → ℝ) : Square V :=
  fromBlocks 1 0 (diagonal x) 1

private def shift (V : Type*) [DecidableEq V] (t : ℝ) : Square V :=
  fromBlocks (t • (1 : Matrix V V ℝ)) 0 0 1

private def rescale (A : Square V) (x : V → ℝ) (t : ℝ) : Square V :=
  left x t * A * right x + shift V t

private theorem transformed_probe (x : V → ℝ) (t : ℝ) (ht : t ≠ 0) :
    left x t * testBlock (fun i => squeeze (x i) t ht) * right x = shift V t := by
  simp only [left,right,testBlock,squeeze,shift,Matrix.fromBlocks_multiply,Matrix.one_mul,
    Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,Matrix.smul_mul,
    Matrix.add_mul,Matrix.diagonal_mul_diagonal]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    by_cases h : i = j <;>
    simp [h]
      <;> field_simp <;> ring

private theorem rescale_det (A : Square V) (x : V → ℝ) (t : ℝ) (ht : t ≠ 0) :
    (rescale A x t).det = (left x t).det *
      (A + testBlock (fun i => squeeze (x i) t ht)).det * (right x).det := by
  unfold rescale
  rw [← transformed_probe x t ht,← Matrix.add_mul,← Matrix.mul_add,Matrix.det_mul,Matrix.det_mul]

private theorem at_zero (A : Square V) (x : V → ℝ) :
    (rescale A x 0).det = (contracted A x).det := by
  have he : (A.toBlocks₁₁ + diagonal x * A.toBlocks₂₁) +
      (A.toBlocks₁₂ + diagonal x * A.toBlocks₂₂) * diagonal x = contracted A x := by
    ext i j
    simp only [contracted,Matrix.of_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    change (A (.inl i) (.inl j) + x i * A (.inr i) (.inl j)) +
      (A (.inl i) (.inr j) + x i * A (.inr i) (.inr j))*x j = _
    ring
  unfold rescale left right shift
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
  simp only [zero_smul,Matrix.fromBlocks_multiply,Matrix.one_mul,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.fromBlocks_add,he,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

private theorem rescale_continuous (A : Square V) (x : V → ℝ) :
    Continuous fun t : ℝ => (rescale A x t).det := by
  have c : Continuous fun t : ℝ => t • (1 : Matrix V V ℝ) :=
    continuous_id.smul continuous_const
  have l : Continuous (left x) :=
    Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const c
  have s : Continuous (shift V) :=
    Continuous.matrix_fromBlocks c continuous_const continuous_const continuous_const
  exact (((l.matrix_mul continuous_const).matrix_mul continuous_const).add s).matrix_det

/-- Four detector settings at each site suffice for all directions at once. -/
theorem Four.limit {A B : Square V} (h : Four A B) (x : V → ℝ) :
    (contracted A x).det = (contracted B x).det := by
  rw [← at_zero A, ← at_zero B]
  apply tendsto_nhds_unique_of_eventuallyEq
    (((rescale_continuous A x).tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    (((rescale_continuous B x).tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [rescale_det A x t ht,rescale_det B x t ht,h.all]

end SpectralGap.Optics
end
#print axioms SpectralGap.Optics.Four.limit
