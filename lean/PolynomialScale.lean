import CountingGap

/-!
# Four-setting entropy bound at polynomial system size

A logarithmic size hypothesis lets us choose the growth factor in
the deletion argument explicitly. Absorbing the extra factor on the
left of the gap estimate keeps the logarithmic dependence on size.
-/

noncomputable section
namespace SpectralGap
open Finset Photon Optics GaussianLoops.Tilt GaussianLoops.Tilt.Winding

variable {V : Type*} [Fintype V] [DecidableEq V] {A B : Cov V}
variable {F G : Finset V → Multiset ℝ} {s : Finset V}
variable {L p : ℝ} {m k r : ℕ}

/-- For N ≤ k^p the per-site bound gains a factor (p log k + 1)/r. -/
theorem polynomial_rate (hm : 1 ≤ m) (hL : 1 ≤ L) (hr₀ : 0 < r)
    (hN : Real.log (Fintype.card V : ℝ) ≤ p * Real.log k)
    (hA : A.IsSymm) (hB : B.IsSymm) (va : valid A k) (vb : valid B k)
    (hr : 2*r+1 ≤ k) (hdata : sameVacuum A B k)
    (hinv : ∀ t, CommonSigns (entries A) (entries B) t → F t = G t)
    (hc : (F s).card = (G s).card)
    (ha : RangeBound (F s) L) (hb : RangeBound (G s) L) (he : Matched (F s) (G s) m)
    (hF : Restricts F s) (hG : Restricts G s) :
    difference (F s) (G s) ≤
      64 * s.card * L * (p * Real.log k + 1) / ((r:ℝ) * (m:ℝ)^2) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr₀
  have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) := by
    by_cases h : Fintype.card V = 0
    · simp [h]
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  let z := (p * Real.log k + 1) / (r:ℝ)
  let ε := Real.exp z - 1
  have hz : 0 < z := div_pos (by linarith) hr'
  have hε : 0 ≤ ε := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz.le)
  have heq : 1 + ε = Real.exp z := by unfold ε; ring
  have hg : (Fintype.card V : ℝ) < (1+ε)^r := by
    rw [heq, ← Real.exp_nat_mul, show (r:ℝ) * z = p * Real.log k + 1 by
      unfold z; field_simp]
    by_cases h : Fintype.card V = 0
    · rw [h, Nat.cast_zero]
      exact Real.exp_pos _
    have hpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (Real.log_lt_iff_lt_exp hpos).mp (by linarith)
  have hd := four_rate hm hL hε hg hA hB va vb hr hdata hinv hc ha hb he hF hG
  have hscale : ε ≤ (1+ε)*z := by
    have h := Real.add_one_le_exp (-z)
    rw [Real.exp_neg] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos z).le
    rw [mul_inv_cancel₀ (Real.exp_pos z).ne'] at h'
    rw [heq]
    unfold ε
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 1+ε by positivity)
  apply hd.trans
  have hL' : 0 ≤ L := by linarith
  calc
    _ ≤ 64 * ((1+ε)*z) * s.card * L / (m:ℝ)^2 := by gcongr
    _ = _ := by unfold z; ring

end SpectralGap
end

#print axioms SpectralGap.polynomial_rate
