import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Patching local gauges by deleting thin boundaries

A ball grows in the underlying undirected graph. On any set of remaining
vertices, some two consecutive balls have a small relative increase.
Keep the inner ball, discard the boundary and recurse on the exterior.
-/

noncomputable section
namespace SpectralGap
open Finset

variable {V G : Type*} [Fintype V] [DecidableEq V]

/-- Radius at most n, allowing each edge in either direction. -/
def ball (E : V → V → Prop) (c : V) : ℕ → Finset V
  | 0 => {c}
  | n+1 => by
    classical
    exact univ.filter fun j =>
      j ∈ ball E c n ∨ ∃ i ∈ ball E c n, E i j ∨ E j i

variable {E : V → V → Prop} {c i j : V} {n r : ℕ} {ε : ℝ}

@[simp] theorem mem_ball_zero : i ∈ ball E c 0 ↔ i = c := by simp [ball]

theorem mem_ball_succ : j ∈ ball E c (n+1) ↔
    j ∈ ball E c n ∨ ∃ i ∈ ball E c n, E i j ∨ E j i := by
  classical
  simp [ball]

theorem ball_succ : ball E c n ⊆ ball E c (n+1) :=
  fun _ hi => mem_ball_succ.mpr (Or.inl hi)

theorem ball_mono (hn : n ≤ r) : ball E c n ⊆ ball E c r := by
  induction hn with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih ball_succ

theorem ball_center (E : V → V → Prop) (c : V) (n : ℕ) : c ∈ ball E c n :=
  ball_mono (Nat.zero_le n) (by simp)

/-- Growth strictly above 1+ε for all r layers would exceed the whole space. -/
theorem thin_layer (E : V → V → Prop) (hε : 0 ≤ ε)
    (hN : (Fintype.card V : ℝ) < (1+ε)^r) (s : Finset V) (hc : c ∈ s) :
    ∃ n < r, ((s ∩ ball E c (n+1)).card : ℝ) ≤ (1+ε)*(s ∩ ball E c n).card := by
  by_contra! h
  have growth (j : ℕ) (hj : j ≤ r) : (1+ε)^j ≤ ((s ∩ ball E c j).card : ℝ) := by
    induction j with
    | zero =>
      rw [pow_zero]
      have hpos : 1 ≤ (s ∩ ball E c 0).card := card_pos.mpr
        ⟨c, mem_inter.mpr ⟨hc,ball_center _ _ _⟩⟩
      exact_mod_cast hpos
    | succ j ih =>
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
        (h j hj).le
  have hcard : ((s ∩ ball E c r).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast card_le_univ _
  exact hN.not_ge ((growth r le_rfl).trans hcard)

/-- On at least 1/(1+ε) of any prescribed vertex set, there is a single
choice of labels satisfying every remaining edge constraint. -/
theorem keep_gauge [Nonempty G] (E : V → V → Prop)
    (ok : V → V → G → G → Prop) (hε : 0 ≤ ε)
    (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ c, ∃ g : V → G,
      ∀ i ∈ ball E c r, ∀ j ∈ ball E c r, E i j → ok i j (g i) (g j))
    (s : Finset V) :
    ∃ K : Finset V, ∃ g : V → G, K ⊆ s ∧
      (s.card : ℝ) ≤ (1+ε)*K.card ∧
      ∀ i ∈ K, ∀ j ∈ K, E i j → ok i j (g i) (g j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨c,hc⟩
    · exact ⟨∅, fun _ => Classical.arbitrary G, by simp⟩
    obtain ⟨n,hn,hb⟩ := thin_layer E hε hN s hc
    let A := s ∩ ball E c n
    let B := s ∩ ball E c (n+1)
    have hAB : A ⊆ B := fun _ hi => mem_inter.mpr ⟨(mem_inter.mp hi).1, ball_succ (mem_inter.mp hi).2⟩
    have hBs : B ⊆ s := inter_subset_left
    have hcs : c ∈ B := mem_inter.mpr ⟨hc, ball_center _ _ _⟩
    have hlt : s \ B ⊂ s := ⟨sdiff_subset, fun he => (mem_sdiff.mp (he hc)).2 hcs⟩
    obtain ⟨K,g,hK,hsize,hg⟩ := ih (s \ B) hlt
    obtain ⟨f,hf⟩ := hlocal c
    have hdisj (j : V) (hj : j ∈ K) : j ∉ A :=
      fun h => (mem_sdiff.mp (hK hj)).2 (hAB h)
    have hsep (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ K) (hij : E i j ∨ E j i) : False := by
      obtain ⟨hs,hb'⟩ := mem_sdiff.mp (hK hj)
      apply hb'
      exact mem_inter.mpr ⟨hs, mem_ball_succ.mpr (Or.inr ⟨i,(mem_inter.mp hi).2,hij⟩)⟩
    refine ⟨A ∪ K, fun i => if i ∈ A then f i else g i,
      union_subset (Subset.trans hAB hBs) (Subset.trans hK sdiff_subset), ?_, ?_⟩
    · have hcard : (s.card : ℝ) = ((s \ B).card : ℝ) + B.card := by
        exact_mod_cast (card_sdiff_add_card_eq_card hBs).symm
      have hd : Disjoint A K := disjoint_left.mpr fun _ hj hk => hdisj _ hk hj
      rw [hcard, card_union_of_disjoint hd, Nat.cast_add, mul_add, add_comm]
      exact add_le_add hb hsize
    · intro i hi j hj hij
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · simp only [hi,hj, ↓reduceIte]
        exact hf i (ball_mono hn.le (mem_inter.mp hi).2)
          j (ball_mono hn.le (mem_inter.mp hj).2) hij
      · exact (hsep i hi j hj (Or.inl hij)).elim
      · exact (hsep j hj i hi (Or.inr hij)).elim
      · simp only [hdisj _ hi, hdisj _ hj, ↓reduceIte]
        exact hg i hi j hj hij

/-- A global gauge after deleting at most ε times the number retained. -/
theorem peel_strong [Nonempty G] (E : V → V → Prop)
    (ok : V → V → G → G → Prop) (hε : 0 ≤ ε)
    (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ c, ∃ g : V → G,
      ∀ i ∈ ball E c r, ∀ j ∈ ball E c r, E i j → ok i j (g i) (g j)) :
    ∃ D : Finset V, ∃ g : V → G, (D.card : ℝ) ≤ ε * Dᶜ.card ∧
      ∀ i ∉ D, ∀ j ∉ D, E i j → ok i j (g i) (g j) := by
  obtain ⟨K,g,hK,hsize,hg⟩ := keep_gauge E ok hε hN hlocal univ
  refine ⟨Kᶜ, g, ?_, ?_⟩
  · rw [compl_compl]
    have he : ((Kᶜ).card : ℝ) + K.card = (univ : Finset V).card := by
      exact_mod_cast card_sdiff_add_card_eq_card hK
    linarith
  · simpa using hg

theorem peel [Nonempty G] (E : V → V → Prop)
    (ok : V → V → G → G → Prop) (hε : 0 ≤ ε)
    (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ c, ∃ g : V → G,
      ∀ i ∈ ball E c r, ∀ j ∈ ball E c r, E i j → ok i j (g i) (g j)) :
    ∃ D : Finset V, ∃ g : V → G, (D.card : ℝ) ≤ ε * Fintype.card V ∧
      ∀ i ∉ D, ∀ j ∉ D, E i j → ok i j (g i) (g j) := by
  obtain ⟨D,g,hD,hg⟩ := peel_strong E ok hε hN hlocal
  exact ⟨D,g,hD.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ _) hε),hg⟩

end SpectralGap
end

#print axioms SpectralGap.peel_strong
#print axioms SpectralGap.peel
