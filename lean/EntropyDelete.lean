import Partition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Entropy stability under deletion and an exponential size obstruction

The assumptions on H are the one-site entropy bounds and the two one-site
triangle inequalities. These are explicit inputs, not a formalization
of the quantum entropy inequalities. No positivity assumptions on H are
needed for the combinatorial argument.
-/
noncomputable section
namespace SpectralGap
open Finset

variable {V : Type*} [DecidableEq V] {C : ℝ}

structure OneSite (H : Finset V → ℝ) (C : ℝ) : Prop where
  cap : ∀ i, H {i} ≤ C
  add : ∀ i s, i ∉ s → H (insert i s) ≤ H s + H {i}
  remove : ∀ i s, i ∉ s → H s ≤ H (insert i s) + H {i}

theorem OneSite.delete {H : Finset V → ℝ} (h : OneSite H C)
    {s t : Finset V} (ht : t ⊆ s) :
    |H s - H t| ≤ C * ((s.card : ℝ) - t.card) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s ⊆ t
    · simp [Subset.antisymm he ht]
    obtain ⟨i,hi,hnt⟩ := Finset.not_subset.mp he
    have he : i ∉ s.erase i := notMem_erase _ _
    have h₁ := h.add i _ he
    have h₂ := h.remove i _ he
    rw [insert_erase hi] at h₁ h₂
    have hs : t ⊆ s.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => hnt (e ▸ hj),ht hj⟩
    have hr := ih _ (erase_ssubset hi) hs
    have hc : ((s.erase i).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hi
    apply (abs_sub_le (H s) (H (s.erase i)) (H t)).trans
    have hstep : |H s - H (s.erase i)| ≤ C := abs_le.mpr
      ⟨by linarith [h.cap i],by linarith [h.cap i]⟩
    rw [← hc]
    linarith

theorem delete_transfer {H J : Finset V → ℝ} (hH : OneSite H C) (hJ : OneSite J C)
    {s t : Finset V} (ht : t ⊆ s) (he : H t = J t) :
    |H s - J s| ≤ 2 * C * ((s.card : ℝ) - t.card) := by
  apply (abs_sub_le (H s) (H t) (J s)).trans
  have hj := hJ.delete ht
  rw [abs_sub_comm (H t) (J s)]
  have hh := hH.delete ht
  rw [he] at hh ⊢
  linarith

variable {r : ℕ} {ε : ℝ}

/-- A finite bound with a relative loss measured against the target set. -/
theorem small_boundary_gap {H J : Finset V → ℝ} (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (cover : ∀ s : Finset V, ∃ t ⊆ s, (s.card : ℝ) ≤ (1+ε)*t.card ∧ H t = J t)
    (s : Finset V) :
    (1+ε)*|H s - J s| ≤ 2*C*ε*s.card := by
  obtain ⟨t,ht,hs,he⟩ := cover s
  have hh := mul_le_mul_of_nonneg_left (delete_transfer hH hJ ht he)
    (show 0 ≤ 1+ε by positivity)
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*C by positivity)
  linarith

/-- Invert the finite obstruction directly. The lower gap δ is per target site. -/
theorem size_bound {n a δ gap : ℝ} (hC : 0 < C) (ha : 0 < a) (hd : 0 < δ)
    (hgap : δ*a ≤ gap)
    (small : ∀ ε : ℝ, 0 ≤ ε → n < (1+ε)^r → (1+ε)*gap ≤ 2*C*ε*a) :
    (1 + δ/(2*C))^r ≤ n := by
  by_contra! h
  have le := small (δ/(2*C)) (by positivity) h
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*C ≠ 0)] at le
  have hg : 0 < gap := lt_of_lt_of_le (by positivity) hgap
  nlinarith [show 0 < δ/(2*C)*gap by positivity]

end SpectralGap
end
#print axioms SpectralGap.delete_transfer
#print axioms SpectralGap.size_bound
