import Vacuum
import Winding
import MinorBarrier

/-!
# A common restriction buys an extra factor in the entropy bound
The interlacing input here is a pair of explicit inequalities for
counting functions of a list and its restriction. Symplectic interlacing
and the passage from physical spectral data to powers are paper inputs.
-/
noncomputable section
namespace SpectralGap
open Finset Photon Optics GaussianLoops.Tilt GaussianLoops.Tilt.Winding

def below (a : Multiset ℝ) (t : ℝ) : ℝ := (a.filter (fun y => y ≤ t)).card

def RangeBound (a : Multiset ℝ) (L : ℝ) : Prop :=
  ∀ y ∈ a, 1 ≤ y ∧ y ≤ L

def Matched (a b : Multiset ℝ) (m : ℕ) : Prop :=
  ∀ j ≤ 2*m, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum

def Interlaces (a c : Multiset ℝ) (q : ℝ) : Prop :=
  ∀ t : ℝ, below c t ≤ below a t ∧ below a t ≤ below c t + 2*q

def difference (a b : Multiset ℝ) :=
  |(a.map thermal).sum - (b.map thermal).sum|

variable {L q ε : ℝ} {m k r : ℕ} {a b c : Multiset ℝ}

theorem interlace_gap (hm : 1 ≤ m) (hL : 1 ≤ L) (hq : 0 ≤ q) (hc : a.card = b.card)
    (ha : RangeBound a L) (hb : RangeBound b L) (he : Matched a b m)
    (h₁ : Interlaces a c q) (h₂ : Interlaces b c q) :
    difference a b ≤ 64*q*L/(m:ℝ)^2 := by
  have hd : ∀ t, |below a t - below b t| ≤ 2*q := by
    intro t
    obtain ⟨h,h'⟩ := h₁ t
    obtain ⟨g,g'⟩ := h₂ t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (thermal_cdf_bound hm hL (show 0 ≤ 2*q by positivity) hc ha hb he hd).trans_eq ?_
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {A B : Cov V}
variable {F G : Finset V → Multiset ℝ} {s : Finset V}

def Restricts (F : Finset V → Multiset ℝ) (s : Finset V) :=
  ∀ t ⊆ s, Interlaces (F s) (F t) ((s.card:ℝ)-t.card)

omit [Fintype V] [DecidableEq V] in
theorem restriction_gap (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hc : (F s).card = (G s).card)
    (ha : RangeBound (F s) L) (hb : RangeBound (G s) L) (he : Matched (F s) (G s) m)
    (hF : Restricts F s) (hG : Restricts G s)
    {t : Finset V} (ht : t ⊆ s) (ht' : F t = G t) :
    difference (F s) (G s) ≤ 64*((s.card:ℝ)-t.card)*L/(m:ℝ)^2 := by
  have h := hG t ht
  rw [← ht'] at h
  exact interlace_gap hm hL (sub_nonneg.mpr (by exact_mod_cast card_le_card ht))
    hc ha hb he (hF t ht) h

theorem four_rate (hm : 1 ≤ m) (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hA : A.IsSymm) (hB : B.IsSymm) (va : valid A k) (vb : valid B k)
    (hr : 2*r+1 ≤ k) (hdata : sameVacuum A B k)
    (hinv : ∀ t, CommonSigns (entries A) (entries B) t → F t = G t)
    (hc : (F s).card = (G s).card)
    (ha : RangeBound (F s) L) (hb : RangeBound (G s) L) (he : Matched (F s) (G s) m)
    (hF : Restricts F s) (hG : Restricts G s) :
    (1+ε)*difference (F s) (G s) ≤ 64*ε*s.card*L/(m:ℝ)^2 := by
  have h := (four_characterization hA hB va vb).mp hdata
  obtain ⟨t,ht,hs,hg⟩ := common_subset hε hN (X := entries A) (Y := entries B)
    (fun u hu => h u (hu.trans hr)) s
  have b := restriction_gap hm hL hc ha hb he hF hG ht (hinv t hg)
  apply (mul_le_mul_of_nonneg_left b (show 0 ≤ 1+ε by positivity)).trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hL' : 0 ≤ L := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hs hL']

end SpectralGap
end
#print axioms SpectralGap.interlace_gap
#print axioms SpectralGap.four_rate
