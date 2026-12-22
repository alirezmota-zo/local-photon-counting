import Partition

/-!
# From small switches to coherent signs on balls

The sign between a root and a vertex at distance at most r is forced by
the constraints on a path of at most r edges. Two paths from the same
root together involve at most 2r+1 vertices. A local assignment on their
union checks every edge between their endpoints.
-/

noncomputable section
namespace SpectralGap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} {label : V → V → ℝ} {c i : V} {r : ℕ} {ε : ℝ}

private def valid (E : V → V → Prop) (label : V → V → ℝ)
    (S : Finset V) (g : V → ℝ) : Prop :=
  (∀ i, g i * g i = 1) ∧ ∀ i ∈ S, ∀ j ∈ S, E i j → label i j = g i * g j

omit [Fintype V] [DecidableEq V] in
private lemma valid.restrict {S R : Finset V} {g : V → ℝ}
    (h : valid E label S g) (hR : R ⊆ S) : valid E label R g :=
  ⟨h.1, fun i hi j hj => h.2 i (hR hi) j (hR hj)⟩

/-- Record just the vertices and forced relative sign of one root path. -/
private lemma forced (label : V → V → ℝ) (hi : i ∈ ball E c r) :
    ∃ S : Finset V, ∃ a : ℝ, c ∈ S ∧ i ∈ S ∧ S.card ≤ r+1 ∧
      ∀ g, valid E label S g → a = g c * g i := by
  induction r generalizing i with
  | zero =>
    obtain rfl := mem_ball_zero.mp hi
    exact ⟨{i}, 1, by simp, by simp, by simp, fun g hg => (hg.1 i).symm⟩
  | succ r ih =>
    rcases mem_ball_succ.mp hi with hi|⟨j,hj,hji⟩
    · obtain ⟨S,a,hc,hi,hs,h⟩ := ih hi
      exact ⟨S,a,hc,hi,by omega,h⟩
    obtain ⟨S,a,hc,hj,hs,h⟩ := ih hj
    obtain ⟨b,hb⟩ : ∃ b : ℝ, ∀ g, valid E label (insert i S) g → b = g j * g i := by
      rcases hji with hji|hij
      · exact ⟨label j i, fun _ hg =>
          hg.2 j (mem_insert_of_mem hj) i (mem_insert_self _ _) hji⟩
      · exact ⟨label i j, fun _ hg =>
          (hg.2 i (mem_insert_self _ _) j (mem_insert_of_mem hj) hij).trans (mul_comm _ _)⟩
    refine ⟨insert i S, a*b, mem_insert_of_mem hc, mem_insert_self _ _,
      (card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
    intro g hg
    rw [h g (hg.restrict (subset_insert _ _)), hb g hg,
      mul_assoc, ← mul_assoc (g j), hg.1, one_mul]

theorem ball_sign (E : V → V → Prop) (label : V → V → ℝ)
    (hlocal : ∀ s : Finset V, s.card ≤ 2*r+1 → ∃ g : V → ℝ,
      (∀ i, g i * g i = 1) ∧ ∀ i ∈ s, ∀ j ∈ s, E i j → label i j = g i * g j)
    (c : V) : ∃ g : V → ℝ, (∀ i, g i * g i = 1) ∧
      ∀ i ∈ ball E c r, ∀ j ∈ ball E c r, E i j → label i j = g i * g j := by
  have witness (i : V) :
      ∃ S : Finset V, ∃ a : ℝ, c ∈ S ∧ S.card ≤ r+1 ∧ a*a = 1 ∧
        (i ∈ ball E c r → i ∈ S ∧ ∀ g, valid E label S g → a = g c * g i) := by
    by_cases hi : i ∈ ball E c r
    · obtain ⟨S,a,hc,hi',hs,h⟩ := forced label hi
      obtain ⟨g,hg⟩ := hlocal S (by omega)
      refine ⟨S,a,hc,hs,?_,fun _ => ⟨hi',h⟩⟩
      rw [h g hg, mul_mul_mul_comm, hg.1, hg.1, one_mul]
    · exact ⟨{c},1,by simp,by simp,by simp,fun h => (hi h).elim⟩
  choose S d hd using witness
  refine ⟨d, fun i => (hd i).2.2.1, ?_⟩
  intro i hi j hj hij
  have hcard : (S i ∪ S j).card ≤ 2*r+1 := by
    have hp : 0 < (S i ∩ S j).card :=
      card_pos.mpr ⟨c, mem_inter.mpr ⟨(hd i).1,(hd j).1⟩⟩
    have ha := (hd i).2.1
    have hb := (hd j).2.1
    have := card_union_add_card_inter (S i) (S j)
    omega
  obtain ⟨g,hg⟩ := hlocal _ hcard
  have hv : valid E label (S i ∪ S j) g := hg
  obtain ⟨hi',hdi⟩ := (hd i).2.2.2 hi
  obtain ⟨hj',hdj⟩ := (hd j).2.2.2 hj
  rw [hdi g (hv.restrict subset_union_left), hdj g (hv.restrict subset_union_right),
    mul_mul_mul_comm, hv.1, one_mul]
  exact hv.2 i (mem_union_left _ hi') j (mem_union_right _ hj') hij

theorem keep_sign (E : V → V → Prop) (label : V → V → ℝ)
    (hε : 0 ≤ ε) (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ s : Finset V, s.card ≤ 2*r+1 → ∃ g : V → ℝ,
      (∀ i, g i * g i = 1) ∧ ∀ i ∈ s, ∀ j ∈ s, E i j → label i j = g i * g j)
    (s : Finset V) :
    ∃ K : Finset V, ∃ g : V → ℝ, K ⊆ s ∧
      (s.card : ℝ) ≤ (1+ε)*K.card ∧ (∀ i, g i * g i = 1) ∧
      ∀ i ∈ K, ∀ j ∈ K, E i j → label i j = g i * g j := by
  let G := {a : ℝ // a*a = 1}
  let : Nonempty G := ⟨⟨1,by simp⟩⟩
  let ok := fun i j (a b : G) => label i j = a.val * b.val
  have hball (c : V) : ∃ g : V → G, ∀ i ∈ ball E c r, ∀ j ∈ ball E c r,
      E i j → ok i j (g i) (g j) := by
    obtain ⟨g,hg,h⟩ := ball_sign E label hlocal c
    exact ⟨fun i => ⟨g i,hg i⟩,h⟩
  obtain ⟨K,g,hK,hsize,h⟩ := keep_gauge E ok hε hN hball s
  exact ⟨K, fun i => (g i).val, hK, hsize, fun i => (g i).property, h⟩

end SpectralGap
end

#print axioms SpectralGap.ball_sign
#print axioms SpectralGap.keep_sign
