import PolynomialScale
import SchurStep
import SchurProbe
import ProbePositive

/-!
# Three equal-strength squeezers recover all the sign information

The prefactor in a one-site Schur complement is exactly a tested
smaller determinant. We recover it by strong induction on site sets.
-/

noncomputable section
namespace SpectralGap.Optics
open Finset Matrix Photon BlockDet

variable {V : Type*} [DecidableEq V] [Fintype V] {A B : Cov V} {k : ℕ}

omit [Fintype V] in
private def removed (s : Finset V) (i : ↥s) :
    ↥(univ.erase i) ≃ ↥(s.erase i.val) where
  toFun x := ⟨x.val.val,mem_erase.mpr ⟨fun h => (mem_erase.mp x.property).1
    (Subtype.ext h),x.val.property⟩⟩
  invFun x := ⟨⟨x.val,(mem_erase.mp x.property).2⟩,
    mem_erase.mpr ⟨fun h => (mem_erase.mp x.property).1
    (congrArg Subtype.val h),mem_univ _⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] in
private def shorten (s : Finset V) (i : ↥s) (d : ↥s → Probe) (j : ↥(s.erase i.val)) :=
  d ((removed s i).symm j).val

omit [Fintype V] in
private theorem erase_det (A : Cov V) (s : Finset V) (d : ↥s → Probe) (i : ↥s) :
    ((view A s + (testBlock d - site i (d i))).submatrix (minorMap i) (minorMap i)).det =
      (view A (s.erase i.val) + testBlock (shorten s i d)).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCongr (removed s i) (removed s i))]
  congr 1
  ext x y
  have ht (x : ↥(univ.erase i)) : x.val ≠ i := (mem_erase.mp x.property).1
  have hu (x : ↥(univ.erase i)) : i ≠ x.val := (ht x).symm
  have ml (x : ↥(univ.erase i)) : minorMap i (.inl x) = .inl x.val := rfl
  have mr (x : ↥(univ.erase i)) : minorMap i (.inr x) = .inr x.val := rfl
  have el (x : ↥(univ.erase i)) : (Equiv.sumCongr (removed s i) (removed s i)) (.inl x) =
      .inl (removed s i x) := rfl
  have er (x : ↥(univ.erase i)) : (Equiv.sumCongr (removed s i) (removed s i)) (.inr x) =
      .inr (removed s i x) := rfl
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply]
  rcases x with x|x <;> rcases y with y|y <;>
    simp only [ml,mr,el,er] <;>
    simp [view, testBlock, site, addBlock, Matrix.diagonal_apply, hu,shorten,
          -Finset.univ_eq_attach] <;> rfl

omit [Fintype V] [DecidableEq V] in
private theorem positive_data (h : A.PosDef) : A.IsSymm := by
  have hi := h.1
  exact isHermitian_iff_isSymm.mp hi

def sameThree (A B : Cov V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s.card ≤ k → ∀ d : ↥s → Probe, (∀ i, Three (d i)) →
    vacuum A s d = vacuum B s d

omit [Fintype V] in
theorem three_to_four (ha : A.PosDef) (hb : B.PosDef) (h : sameThree A B k) :
    sameVacuum A B k := by
  apply (vacuum_iff (settings_valid ha k) (settings_valid hb k)).mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    refine three_extend (fun d => (view A s + testBlock d).det)
      (fun d => (view B s + testBlock d).det) ?_ ?_
    · intro d hd
      have hp := settings_valid ha k s hs d (fun i => Or.inr (hd i))
      have hq := settings_valid hb k s hs d (fun i => Or.inr (hd i))
      have eq := h s hs d hd
      unfold vacuum at eq
      have h' := (div_eq_div_iff (Real.sqrt_pos.mpr hp).ne' (Real.sqrt_pos.mpr hq).ne').mp eq
      have e := mul_left_cancel₀ (by positivity : (2:ℝ)^s.card ≠ 0) h'
      have e' := congrArg (fun u : ℝ => u^2) e
      simpa only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le] using e'.symm
    · intro d hd i
      have ht := erase_ssubset i.property
      have hsize := (card_le_card ht.1).trans hs
      have hshort : ∀ j, Standard (shorten s i d j) := fun j => hd _
      have he := ih _ ht hsize (shorten s i d) hshort
      have hu := settings_valid ha k _ hsize (shorten s i d) hshort
      obtain ⟨a,b,c,h₁,h₂,fa⟩ := schur_probe _ ((settings_positive ha s d hd).2 i) i
      obtain ⟨x,y,z,h₃,h₄,fb⟩ := schur_probe _ ((settings_positive hb s d hd).2 i) i
      refine ⟨a,b,c,x,y,z,_,h₁,h₂,h₃,h₄,hu,?_⟩
      intro p
      simp only [test_update,← add_assoc]
      constructor
      · rw [fa p,erase_det]
      · rw [fb p,erase_det, he]

theorem three_characterization (ha : A.PosDef) (hb : B.PosDef) :
    sameThree A B k ↔ ∀ s : Finset V, s.card ≤ k → CommonSigns (entries A) (entries B) s := by
  rw [← four_characterization (positive_data ha) (positive_data hb)
    (settings_valid ha k) (settings_valid hb k)]
  exact ⟨three_to_four ha hb,fun h s hs d hd => h s hs d fun i => Or.inr (hd i)⟩


theorem three_barrier {C δ : ℝ} {r : ℕ} {H J : Finset V → ℝ}
    (ha : A.PosDef) (hb : B.PosDef)
    (hH : OneSite H C) (hJ : OneSite J C) (hC : 0 < C) (hδ : 0 < δ)
    (hr : 2*r+1 ≤ k) (hdata : sameThree A B k)
    (hinv : ∀ t, CommonSigns (entries A) (entries B) t → H t = J t)
    (s : Finset V) (hs : 0 < s.card) (hgap : δ*s.card ≤ |H s - J s|) :
    (1+δ/(2*C))^r ≤ (Fintype.card V : ℝ) :=
  four_barrier (positive_data ha) (positive_data hb) (settings_valid ha k) (settings_valid hb k)
    hH hJ hC hδ hr (three_to_four ha hb hdata) hinv s hs hgap

theorem three_rate {m r : ℕ} {L p : ℝ} {F G : Finset V → Multiset ℝ} {s : Finset V}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hr₀ : 0 < r)
    (hN : Real.log (Fintype.card V : ℝ) ≤ p * Real.log k)
    (hA : A.PosDef) (hB : B.PosDef)
    (hr : 2*r+1 ≤ k) (hdata : sameThree A B k)
    (hinv : ∀ t, CommonSigns (entries A) (entries B) t → F t = G t)
    (hc : (F s).card = (G s).card)
    (ha : RangeBound (F s) L) (hb : RangeBound (G s) L) (he : Matched (F s) (G s) m)
    (hF : Restricts F s) (hG : Restricts G s) :
    difference (F s) (G s) ≤
      64 * s.card * L * (p * Real.log k + 1) / ((r:ℝ) * (m:ℝ)^2) :=
  polynomial_rate hm hL hr₀ hN (positive_data hA) (positive_data hB)
    (settings_valid hA k) (settings_valid hB k) hr (three_to_four hA hB hdata)
    hinv hc ha hb he hF hG

end SpectralGap.Optics
end
#print axioms SpectralGap.Optics.three_characterization
#print axioms SpectralGap.Optics.three_barrier
#print axioms SpectralGap.Optics.three_rate
