import PhotonLaw
import Existence

/-!
# Fixed-energy witnesses with locally identical photon statistics

We retain the stronger output of the switching step in the tensor and
compression construction of TensorRows and Existence. In particular, the
witnesses here give more than equality of the local mode multisets.
-/
noncomputable section
namespace SpectralGap.Photon
open Matrix Finset GaussianLoops.Fluctuation GaussianLoops.Tilt

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

section Tensor
variable {J : Type} [Fintype J] [DecidableEq J] {a m p k D : ℕ}

private theorem tensor_switch (hk : 2*(k:ℤ)+2 < a) (hm : 4*a+2 < m)
    (B : AdaptedBasis m a J) (u : Fin D → Fin p → J)
    (hi : Function.Injective u) (hj : ∀ i j, u i ≠ B.flip ∘ u j)
    (good : ∀ i, ∃ c, |B.grade (u i c)| = (a:ℤ)) :
    ∃ (U : Fin D → samples p m → ℝ) (P Q : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0) ∧
      (∀ i j, ∑ x, U i x * (signs x * U j x) = 0) ∧
      (∀ i j, P i j = ∑ x, U i x * U j x * value x) ∧
      (∀ i j, Q i j = ∑ x, U i x * (signs x * U j x) * value x) ∧
      (∀ i, (P-Q) i i = 1) ∧
      (∀ i, (∑ j, ((P+Q) i j)^2 ≤ 1321) ∧ (∑ j, ((P-Q) i j)^2 ≤ 1321)) ∧
      (∀ S : Finset (Fin D ⊕ Fin D), S.card ≤ k →
        Switch (doubleShear (P-Q)) (doubleShear (P+Q)) S) := by
  let w (i : Fin D) := B.flip ∘ u i
  let U (i : Fin D) := wave B.row (u i)
  let W (i : Fin D) := wave B.row (w i)
  let e (i : Fin D) := ∏ c, B.sign (u i c)
  have he (i : Fin D) : (e i)^2 = 1 := by simp [e, ← prod_pow, B.sign_sq]
  have ht (i : Fin D) (x : samples p m) : signs x * U i x = e i * W i x :=
    tensor_twist B (u i) x
  have hw : Function.Injective w := by
    intro i j h
    exact hi (funext fun c => B.flip.injective (congrFun h c))
  have hu (i j) : ∑ x, U i x * U j x = if i = j then 1 else 0 := by
    simp only [U,tensor_orth,hi.eq_iff]
  have hw' (i j) : ∑ x, W i x * W j x = if i = j then 1 else 0 := by
    simp only [W,tensor_orth,hw.eq_iff]
  have huw (i j) : ∑ x, U i x * W j x = 0 :=
    (tensor_orth B (u i) (w j)).trans (ite_eq_right (hj i j))
  let l := List.finRange p
  let P : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => coeff l score B.row (u i) (u j)
  let Q : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => e j * coeff l score B.row (u i) (w j)
  have band := adapted_band hm B.grade B.row B.adapted
  have hl := List.nodup_finRange p
  have hc (c : Fin p) : c ∈ l := by simp [l]
  have ha : 0 < a := by omega
  have moments (i : Fin D) :
      P i i = 1 ∧ ∑ x, U i x ^ 2 * value x ^ 2 ≤ 1321 := by
    obtain ⟨c, hs⟩ := good i
    have hn (j : J) : ∑ g, B.row j g ^ 2 = 1 := by
      simp only [sq, B.orth, ite_true]
    exact flat_moments (by omega) l hl c (hc c) B.row (u i) (fun t => hn _)
      ((B.adapted _).flat ha hs (hn _))
  let z := fun i c => B.grade (u i c)
  have hP (i j : Fin D) (h : P i j ≠ 0) (c : Fin p) : |z i c - z j c| ≤ 1 := by
    by_contra! hh
    exact h (lifted_band l hl c (hc c) score B.row (u i) (u j) (band _ _ hh))
  have hQ (i j : Fin D) (h : Q i j ≠ 0) (c : Fin p) : |z i c + z j c| ≤ 1 := by
    by_contra! hh
    have ht' : 1 < |B.grade (u i c) - B.grade (w j c)| := by
      simp only [w, Function.comp_apply, B.flip_grade, sub_neg_eq_add]
      exact hh
    exact h (mul_eq_zero_of_right _ (lifted_band l hl c (hc c) score B.row (u i) (w j) (band _ _ ht')))
  have high (i : Fin D) : ∃ c, 2*(k:ℤ)+2 < |z i c| := by
    obtain ⟨c,h⟩ := good i
    exact ⟨c,hk.trans_eq h.symm⟩
  have rows := band_row_estimate (h := z) U W P Q value e he hu hw' huw
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => by obtain ⟨c,hh⟩ := high i; exact ⟨c, by omega⟩)
    hP hQ (fun i => (moments i).2)
  refine ⟨U,P,Q,hu,?_,fun _ _ => rfl,?_,?_,fun i => (rows i).2,
    double_local_switch (h := z) high P Q hP hQ⟩
  · intro i j
    simp_rw [ht, mul_left_comm (U i _) (e j), ← mul_sum, huw, mul_zero]
  · intro i j
    change e j * (∑ x, U i x * W j x * value x) = _
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [ht]; ring
  · intro i
    rw [Matrix.sub_apply, (moments i).1, (rows i).1, sub_zero]

end Tensor

private lemma row_double {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (h : ∀ i, ∑ j, (M i j)^2 ≤ 1321) (i : V ⊕ V) :
    doubleShear M i i = 0 ∧ ∑ j, (doubleShear M i j)^2 ≤ 1321 := by
  cases i with
  | inl x => simpa [doubleShear,Fintype.sum_sum_type] using h x
  | inr x => simpa [doubleShear,Fintype.sum_sum_type] using h x

/-- All small covariances agree up to site signs. Both entropy gaps hold on
the very same pair, at per-site occupation at most 1321/4. -/
structure Witness (k : ℕ) {D : ℕ} (P N : Matrix (Sites D) (Sites D) ℝ) : Prop where
  pos : 0 < D
  symmP : P.IsSymm
  symmN : N.IsSymm
  energyP : ∀ i, P i i = 0 ∧ ∑ j, (P i j)^2 / 4 ≤ 1321/4
  energyN : ∀ i, N i i = 0 ∧ ∑ j, (N i j)^2 / 4 ≤ 1321/4
  local_switch : ∀ S : Finset (Sites D), S.card ≤ k → Switch N P S
  thermal_gap : 3 * (Fintype.card (Sites D) : ℝ) / 20 ≤ gapOnHalf P N thermal
  renyi_gap : 3 * (Fintype.card (Sites D) : ℝ) / 20 ≤ gapOnHalf P N (fun y => Real.log y/2)

theorem photon_cutoff (k : ℕ) :
    ∃ (D : ℕ) (P N : Matrix (Sites D) (Sites D) ℝ), Witness k P N := by
  classical
  let a := 2*k+3
  let m := 4*a+4
  have ha : 0 < a := by unfold a; omega
  have hk : 2*(k:ℤ)+2 < (a:ℤ) := by unfold a; omega
  have hm : 4*a+2 < m := by unfold m; omega
  have hm' : 4 ≤ m := by unfold m; omega
  have hev : Even m := by rw [Nat.even_iff]; unfold m; omega
  have hR : 0 < cap m := by unfold cap; positivity
  obtain ⟨J,inst,dec,⟨B⟩⟩ := adapted_basis_exists hm
  obtain ⟨p,D,hp,hD,hsize,u,hi,hj,good⟩ := representatives ha B hR
  obtain ⟨U,P,Q,hu,huw,hP,hQ,hd,hr,hs⟩ := tensor_switch hk hm B u hi hj good
  obtain ⟨hn,Y,hy,hM⟩ := restriction signs value U sign_cases hu huw P Q hP hQ (value_minus hev)
  let X := {x : samples p m // signs x = 1}
  have hx : (Fintype.card X : ℝ) = (Fintype.card (samples p m) : ℝ)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast word_sector_card hm' hp
  have hsize' : ((Fintype.card X : ℝ) - Fintype.card (Fin D)) * cap m ≤
      (Fintype.card (Fin D) : ℝ)*10 := by rwa [hx,Fintype.card_fin]
  have plus : (P+Q).IsSymm := by
    ext i j
    rw [transpose_apply, hM, hM]
    apply sum_congr rfl
    intro x _
    ring
  have hgap (H : ℝ → ℝ) (h : ∀ y, 1 ≤ y → Real.log y/2 ≤ H y ∧ H y ≤ Real.log y/2+1) :
      3 * (Fintype.card (Sites D) : ℝ) / 20 ≤
      gapOnHalf (doubleShear (P+Q)) (doubleShear (P-Q)) H := by
    have hw := SpectralGap.sector_gap Y (fun x => value x.val) hy
      (fun x => value_plus hev x.val x.property) hsize' (P+Q) (P-Q) hM hn hd H h
    rw [show Fintype.card (Sites D) = _ from Fintype.card_sum, Nat.cast_add]
    unfold gapOnHalf
    linarith
  refine ⟨D,_,_,⟨hD,doubleShear_symm plus,
    doubleShear_symm (isHermitian_iff_isSymm.mp hn.isHermitian),?_,?_,
    hs, hgap thermal thermal_bounds,
    hgap _ (fun _ _ => ⟨le_rfl,by linarith⟩)⟩⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := row_double (P+Q) (fun i => (hr i).1) i
    rw [← sum_div]
    exact ⟨h₁,div_le_div_of_nonneg_right h₂ (by norm_num)⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := row_double (P-Q) (fun i => (hr i).2) i
    rw [← sum_div]
    exact ⟨h₁,div_le_div_of_nonneg_right h₂ (by norm_num)⟩

variable {k D : ℕ} {P N : Matrix (Sites D) (Sites D) ℝ}

theorem Witness.local_data (h : Witness k P N) (S : Finset (Sites D)) (hs : S.card ≤ k) :
    shearModes P S = shearModes N S ∧
    counts (covariance P S) = counts (covariance N S) ∧
    ∀ L : LocalOptics ↥S,
      counts (L.apply (covariance P S)) = counts (L.apply (covariance N S)) := by
  have H := h.local_switch S hs
  exact ⟨H.modes.symm,H.counts_eq.symm,fun L => (H.optical_counts_eq L).symm⟩

end SpectralGap.Photon
end
#print axioms SpectralGap.Photon.photon_cutoff
#print axioms SpectralGap.Photon.Witness.local_data
