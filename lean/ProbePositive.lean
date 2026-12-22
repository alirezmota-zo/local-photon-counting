import Vacuum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positivity of full and partially removed standard probes

The same quadratic form argument treats an arbitrary nonnegative
weight on each local probe. A zero weight removes that site.
-/
noncomputable section
namespace SpectralGap.Optics
open Matrix Photon Finset

private lemma probe_form {p : Probe} (h : Standard p) (x y : ℝ) :
    0 ≤ x * (p.a * x + p.b * y) + y * (p.b * x + p.c * y) := by
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [identity, horiz, vert, tilt] <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x+y)]

variable {V : Type*} [DecidableEq V] [Fintype V]

private def weightedProbe (d : V → Probe) (w : V → ℝ) : Square V :=
  fromBlocks (diagonal fun i => w i * (d i).a) (diagonal fun i => w i * (d i).b)
    (diagonal fun i => w i * (d i).b) (diagonal fun i => w i * (d i).c)

private lemma weighted_nonneg (d : V → Probe) (hd : ∀ i, Standard (d i))
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) : (weightedProbe d w).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    rintro (i|i) (j|j) <;> by_cases e : i = j <;>
      simp [weightedProbe, e, Ne.symm]
  · intro x
    simp only [weightedProbe, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have h := mul_nonneg (hw i) (probe_form (hd i) (x (.inl i)) (x (.inr i)))
    simp [mulVec, dotProduct, diagonal_apply]
    linarith

omit [Fintype V] in
lemma settings_positive {A : Cov V} (hA : A.PosDef) (s : Finset V)
    (d : ↥s → Probe) (hd : ∀ j, Standard (d j)) :
    (view A s + testBlock d).PosDef ∧
      ∀ i, (view A s + (testBlock d - site i (d i))).PosDef := by
  have hv : (view A s).PosDef := by
    apply hA.submatrix
    rintro (i|i) (j|j) <;> simp
  constructor
  · apply hv.add_posSemidef
    simpa [weightedProbe, testBlock] using weighted_nonneg d hd (fun _ => 1) (by simp)
  · intro i
    let w : ↥s → ℝ := fun j => if j = i then 0 else 1
    have hw (j : ↥s) : 0 ≤ w j := by unfold w; split <;> norm_num
    have he : testBlock d - site i (d i) = weightedProbe d w := by
      ext x y
      rcases x with x|x <;> rcases y with y|y <;>
        by_cases hx : x = i <;> by_cases hy : y = i <;>
        simp [testBlock, site, BlockDet.addBlock, weightedProbe, w, diagonal_apply,
          hx, hy, Ne.symm]
    rw [he]
    exact hv.add_posSemidef (weighted_nonneg d hd w hw)

omit [Fintype V] in
theorem settings_valid {A : Cov V} (hA : A.PosDef) (k : ℕ) : valid A k := by
  intro s _ d hd
  exact (settings_positive hA s d hd).1.det_pos

end SpectralGap.Optics
end

#print axioms SpectralGap.Optics.settings_positive
