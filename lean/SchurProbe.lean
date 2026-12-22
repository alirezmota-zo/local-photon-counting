import Vacuum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Schur elimination of all sites except a single probe

The conditional two-by-two block has positive diagonal entries, and
the prefactor is the principal determinant that omits both quadratures
of the probe site. The formula holds for every symmetric probe.
-/
noncomputable section
namespace SpectralGap.Optics
open Matrix Finset BlockDet
variable {V : Type*} [DecidableEq V] [Fintype V]

def minorMap (i : V) :
    (↥(univ.erase i) ⊕ ↥(univ.erase i)) → V ⊕ V :=
  Sum.map Subtype.val Subtype.val

theorem minorMap_injective (i : V) : Function.Injective (minorMap i) :=
  Subtype.val_injective.sumMap Subtype.val_injective

private def pick (i : V) (k : Fin 2) : V ⊕ V :=
  if k = 0 then Sum.inl i else Sum.inr i

private def splitSite (i : V) :
    (Fin 2 ⊕ (↥(univ.erase i) ⊕ ↥(univ.erase i))) ≃ (V ⊕ V) := by
  refine Equiv.ofBijective (Sum.elim (pick i) (minorMap i)) ⟨?_,?_⟩
  · refine Sum.elim_injective.mpr ⟨?_,minorMap_injective _,?_⟩
    · intro a b he
      fin_cases a <;> fin_cases b <;> simp [pick] at he ⊢
    · rintro a (b|b) <;> have hb := (mem_erase.mp b.property).1 <;>
        fin_cases a <;> simp [pick,minorMap,Ne.symm hb]
  · rintro (x|x) <;> by_cases h : x = i
    · subst x; exact ⟨.inl 0,rfl⟩
    · exact ⟨.inr (.inl ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩⟩),rfl⟩
    · subst x; exact ⟨.inl 1,rfl⟩
    · exact ⟨.inr (.inr ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩⟩),rfl⟩

private def probeMatrix (p : Probe) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then (if i = 0 then p.a else p.c) else p.b

private theorem split_probe (i : V) (p : Probe) :
    (site i p).submatrix (splitSite i) (splitSite i) =
      fromBlocks (probeMatrix p) 0 0 0 := by
  ext x y
  change site i p (Sum.elim (pick i) (minorMap i) x) (Sum.elim (pick i) (minorMap i) y) = _
  rcases x with x|(x|x) <;> rcases y with y|(y|y)
  · fin_cases x <;> fin_cases y <;> simp [site,addBlock,pick,probeMatrix]
  · have hy := (mem_erase.mp y.property).1
    fin_cases x <;> simp [site,addBlock,pick,minorMap,Ne.symm hy]
  · have hy := (mem_erase.mp y.property).1
    fin_cases x <;> simp [site,addBlock,pick,minorMap,Ne.symm hy]
  · have hx := (mem_erase.mp x.property).1
    fin_cases y <;> simp [site,addBlock,pick,minorMap,Ne.symm hx]
  · have hx := (mem_erase.mp x.property).1
    simp [site,addBlock,minorMap,Ne.symm hx]
  · have hx := (mem_erase.mp x.property).1
    simp [site,addBlock,minorMap,Ne.symm hx]
  · have hx := (mem_erase.mp x.property).1
    fin_cases y <;> simp [site,addBlock,pick,minorMap,Ne.symm hx]
  · have hx := (mem_erase.mp x.property).1
    simp [site,addBlock,minorMap,Ne.symm hx]
  · have hx := (mem_erase.mp x.property).1
    simp [site,addBlock,minorMap,Ne.symm hx]

private theorem two_by_two {κ : Type*} [DecidableEq κ] [Fintype κ]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) κ ℝ) (D : Matrix κ κ ℝ)
    (h : (fromBlocks A B Bᴴ D).PosDef) (hd : D.PosDef) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ p : Probe,
      (fromBlocks (A + probeMatrix p) B Bᴴ D).det =
      D.det * ((a+p.a)*(c+p.c)-(b+p.b)^2) := by
  let _ := hd.isUnit.invertible
  let S := A - B * D⁻¹ * Bᴴ
  have hs : S.PosSemidef := (Matrix.PosDef.fromBlocks₂₂ A B hd).mp h.posSemidef
  have ht : 0 < S.det := by
    have hp := h.det_pos
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
      mul_pos_iff_of_pos_left hd.det_pos] at hp
    exact hp
  have h10 : S 1 0 = S 0 1 := (isHermitian_iff_isSymm.mp hs.isHermitian).apply 0 1
  rw [Matrix.det_fin_two,h10] at ht
  have hprod : 0 < S 0 0 * S 1 1 := by nlinarith [sq_nonneg (S 0 1)]
  refine ⟨S 0 0,S 0 1,S 1 1,?_,?_,?_⟩
  · exact lt_of_le_of_ne hs.diag_nonneg (left_ne_zero_of_mul hprod.ne').symm
  · exact lt_of_le_of_ne hs.diag_nonneg (right_ne_zero_of_mul hprod.ne').symm
  intro p
  have he : A + probeMatrix p - B * D⁻¹ * Bᴴ = S + probeMatrix p := by
    simp only [S,sub_eq_add_neg]
    exact add_right_comm _ _ _
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, he, Matrix.det_fin_two]
  simp [probeMatrix,h10,pow_two]

theorem schur_probe (M : Square V) (hM : M.PosDef) (i : V) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ p : Probe,
      (M + site i p).det = (M.submatrix (minorMap i) (minorMap i)).det *
        ((a+p.a)*(c+p.c)-(b+p.b)^2) := by
  let A := M.submatrix (pick i) (pick i)
  let B := M.submatrix (pick i) (minorMap i)
  let D := M.submatrix (minorMap i) (minorMap i)
  have hb : Bᴴ = M.submatrix (minorMap i) (pick i) := by
    rw [show B = _ from rfl,Matrix.conjTranspose_submatrix,hM.isHermitian.eq]
  have he : M.submatrix (splitSite i) (splitSite i) = fromBlocks A B Bᴴ D := by
    rw [hb]
    ext x y
    cases x <;> cases y <;> rfl
  have hp := hM.submatrix (splitSite i).injective
  rw [he] at hp
  obtain ⟨a,b,c,ha,hc,h⟩ := two_by_two A B D hp (hM.submatrix (minorMap_injective i))
  refine ⟨a,b,c,ha,hc,fun p => ?_⟩
  rw [← Matrix.det_submatrix_equiv_self (splitSite i) (M + site i p)]
  simp only [Matrix.submatrix_add,Pi.add_apply,he,split_probe,Matrix.fromBlocks_add,add_zero]
  exact h p

end SpectralGap.Optics
end
#print axioms SpectralGap.Optics.schur_probe
