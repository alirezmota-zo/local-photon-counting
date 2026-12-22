import Minors
import SignBarrier
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A size barrier from scalar principal minors

Only tests contained in the target set are needed. Applying the sign
partition to the subtype of target indices makes the size bound depend
on the target cardinality rather than on the number of ambient sites.
-/
noncomputable section
namespace SpectralGap.Minors
open Matrix Finset

variable {V : Type*} [DecidableEq V] {r : ℕ} {ε C δ : ℝ}
variable {X Y : Matrix V V ℝ} {A : Finset V}

/-- Entries match after independent sign changes at the retained sites. -/
def Signs (X Y : Matrix V V ℝ) (K : Finset V) : Prop :=
  ∃ d : V → ℝ, (∀ i, d i * d i = 1) ∧ ∀ i ∈ K, ∀ j ∈ K, X i j = d i * Y i j * d j

/-- Recover a common gauge on almost the entire target. -/
theorem minor_subset (hx : X.IsSymm) (hy : Y.IsSymm) (hε : 0 ≤ ε)
    (hN : (A.card : ℝ) < (1+ε)^r)
    (hlocal : ∀ t ⊆ A, t.card ≤ 2*r+1 → principal X t = principal Y t) :
    ∃ K ⊆ A, (A.card : ℝ) ≤ (1+ε)*K.card ∧ Signs X Y K := by
  let e : ↥A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let U (M : Matrix V V ℝ) (i j : ↥A) (_ : Unit) := M i.val j.val
  have sub (s : Finset ↥A) : s.map e ⊆ A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  have h (s : Finset ↥A) (hs : s.card ≤ 2*r+1) : CommonSigns (U X) (U Y) s := by
    have eq (t : Finset V) (ht : t ⊆ s.map e) : principal X t = principal Y t := by
      apply hlocal t (ht.trans (sub s))
      exact (card_le_card ht).trans (by rwa [card_map])
    obtain ⟨d,hd,hg⟩ := principal_signs (s.map e) hx hy eq
    refine ⟨fun i => d i.val,fun i => hd _,?_⟩
    exact fun i hi j hj _ => hg _ (mem_map.mpr ⟨i,hi,rfl⟩) _ (mem_map.mpr ⟨j,hj,rfl⟩)
  have hn : (Fintype.card ↥A : ℝ) < (1+ε)^r := by rwa [Fintype.card_coe]
  obtain ⟨S,_,hc,d,hd,hg⟩ := common_subset hε hn h univ
  rw [card_univ,Fintype.card_coe] at hc
  refine ⟨S.map e,sub S,by rwa [card_map],?_⟩
  let g (i : V) := if hi : i ∈ A then d ⟨i,hi⟩ else 1
  have ge (i : ↥A) : g (e i) = d i := by simp [g,e,i.property]
  refine ⟨g,?_,?_⟩
  · intro i
    unfold g
    split <;> simp [hd]
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    rw [ge,ge]
    exact hg x hx y hy ()

/-- Ambient-size variant. -/
theorem minor_subset_ambient [Fintype V] (hx : X.IsSymm) (hy : Y.IsSymm) (hε : 0 ≤ ε)
    (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ t ⊆ A, t.card ≤ 2*r+1 → principal X t = principal Y t) :
    ∃ K ⊆ A, (A.card : ℝ) ≤ (1+ε)*K.card ∧ Signs X Y K :=
  minor_subset hx hy hε (lt_of_le_of_lt (by exact_mod_cast card_le_univ A) hN) hlocal

theorem minor_entropy {H J : Finset V → ℝ}
    (hx : X.IsSymm) (hy : Y.IsSymm) (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hN : (A.card : ℝ) < (1+ε)^r)
    (hlocal : ∀ t ⊆ A, t.card ≤ 2*r+1 → principal X t = principal Y t)
    (hinv : ∀ t ⊆ A, Signs X Y t → H t = J t) :
    (1+ε)*|H A - J A| ≤ 2*C*ε*A.card := by
  obtain ⟨K,hK,hsize,hs⟩ := minor_subset hx hy hε hN hlocal
  have h := mul_le_mul_of_nonneg_left (delete_transfer hH hJ hK (hinv K hK hs))
    (show 0 ≤ 1+ε by positivity)
  have h' := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2*C by positivity)
  linarith

theorem minor_entropy_ambient [Fintype V] {H J : Finset V → ℝ}
    (hx : X.IsSymm) (hy : Y.IsSymm) (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ t ⊆ A, t.card ≤ 2*r+1 → principal X t = principal Y t)
    (hinv : ∀ t ⊆ A, Signs X Y t → H t = J t) :
    (1+ε)*|H A - J A| ≤ 2*C*ε*A.card :=
  minor_entropy hx hy hH hJ hC hε (lt_of_le_of_lt (by exact_mod_cast card_le_univ A) hN)
    hlocal hinv

theorem minor_barrier {H J : Finset V → ℝ}
    (hx : X.IsSymm) (hy : Y.IsSymm) (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 < C) (hδ : 0 < δ)
    (hlocal : ∀ t ⊆ A, t.card ≤ 2*r+1 → principal X t = principal Y t)
    (hinv : ∀ t ⊆ A, Signs X Y t → H t = J t)
    (ha : 0 < A.card) (hgap : δ*A.card ≤ |H A - J A|) :
    (1+δ/(2*C))^r ≤ (A.card : ℝ) :=
  size_bound hC (by exact_mod_cast ha) hδ hgap
    (fun _ hε hn => minor_entropy hx hy hH hJ hC.le hε hn hlocal hinv)

section Shear
variable [Fintype V]

/-- On an independent set of a shear graph the reduced mode matrices
are principal blocks of a single real symmetric matrix. -/
theorem independent_mode (h : ∀ i ∈ A, ∀ j ∈ A, X i j = 0) {t : Finset V} (ht : t ⊆ A) :
    shearMode X t = (1+X^2).submatrix (Subtype.val : ↥t → V) Subtype.val := by
  have he : X.submatrix (Subtype.val : ↥t → V) Subtype.val = (0 : Matrix ↥t ↥t ℝ) := by
    ext i j
    exact h i (ht i.property) j (ht j.property)
  rw [shearMode,he,zero_pow (by decide : 2 ≠ 0),sub_zero]
  simp only [submatrix_add,Pi.add_apply,submatrix_one _ Subtype.val_injective]

theorem independent_product (hx : X.IsSymm)
    (h : ∀ i ∈ A, ∀ j ∈ A, X i j = 0) {t : Finset V} (ht : t ⊆ A) :
    (shearModes X t).prod = principal (1+X^2) t := by
  rw [shearModes,independent_mode h ht,principal]
  apply Eq.symm
  apply Matrix.det_eq_prod_roots_charpoly_of_splits
  apply Matrix.IsHermitian.splits_charpoly
  exact isHermitian_iff_isSymm.mpr ((isSymm_one.add (hx.pow 2)).submatrix _)

theorem independent_equal (hx : ∀ i ∈ A, ∀ j ∈ A, X i j = 0)
    (hy : ∀ i ∈ A, ∀ j ∈ A, Y i j = 0) {t : Finset V} (ht : t ⊆ A)
    (h : Signs (1+X^2) (1+Y^2) t) : shearModes X t = shearModes Y t := by
  obtain ⟨d,hd,h⟩ := h
  let D := Matrix.diagonal (fun i : ↥t => d i.val)
  have hd' : D*D = 1 := by simp [D,diagonal_mul_diagonal,hd]
  have he : (1+X^2).submatrix (Subtype.val : ↥t → V) Subtype.val =
      D * (1+Y^2).submatrix Subtype.val Subtype.val * D := by
    ext i j
    unfold D
    rw [mul_diagonal,diagonal_mul]
    exact h i i.property j j.property
  rw [shearModes,shearModes,independent_mode hx ht,independent_mode hy ht,
    he,charpoly_mul_comm,← Matrix.mul_assoc,hd',Matrix.one_mul]

/-- For an independent target, agreement of the products of local squared
modes already forces the size obstruction. In particular one can take
either side of a bipartite shear. -/
theorem independent_barrier (f : ℝ → ℝ) (hx : X.IsSymm) (hy : Y.IsSymm)
    (hax : ∀ i ∈ A, ∀ j ∈ A, X i j = 0) (hay : ∀ i ∈ A, ∀ j ∈ A, Y i j = 0)
    (hH : OneSite (modeSum X f) C) (hJ : OneSite (modeSum Y f) C)
    (hC : 0 < C) (hδ : 0 < δ)
    (hlocal : ∀ t ⊆ A, t.card ≤ 2*r+1 → (shearModes X t).prod = (shearModes Y t).prod)
    (ha : 0 < A.card) (hgap : δ*A.card ≤ |modeSum X f A - modeSum Y f A|) :
    (1+δ/(2*C))^r ≤ (A.card : ℝ) := by
  refine minor_barrier (isSymm_one.add (hx.pow 2)) (isSymm_one.add (hy.pow 2)) hH hJ hC hδ
    ?_ ?_ ha hgap
  · intro t ht hc
    rw [← independent_product hx hax ht,← independent_product hy hay ht,hlocal t ht hc]
  · intro t ht h
    rw [modeSum,modeSum,independent_equal hax hay ht h]

end Shear

end SpectralGap.Minors
end
#print axioms SpectralGap.Minors.minor_subset
#print axioms SpectralGap.Minors.minor_entropy
#print axioms SpectralGap.Minors.minor_barrier
#print axioms SpectralGap.Minors.independent_barrier
