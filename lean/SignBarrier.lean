import PartitionSign
import EntropyDelete
import PhotonLaw

/-!
# An exponential obstruction for covariance signs
The twos in the radius come from synchronizing two paths at a time.
The entropy axioms are isolated in OneSite. The signs for different
observed sets do not have to agree.
-/
noncomputable section
namespace SpectralGap
open Finset

variable {V I : Type*} [DecidableEq V] [Fintype V] {r : ℕ} {ε C δ : ℝ}

def CommonSigns (X Y : V → V → I → ℝ) (s : Finset V) : Prop :=
  ∃ g : V → ℝ, (∀ i, g i * g i = 1) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ a, X i j a = g i * Y i j a * g j

theorem common_subset {X Y : V → V → I → ℝ}
    (hε : 0 ≤ ε) (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ t : Finset V, t.card ≤ 2*r+1 → CommonSigns X Y t)
    (s : Finset V) :
    ∃ K ⊆ s, (s.card : ℝ) ≤ (1+ε)*K.card ∧ CommonSigns X Y K := by
  classical
  let E := fun i j => ∃ a, Y i j a ≠ 0
  let label : V → V → ℝ := fun i j =>
    if h : E i j then X i j h.choose / Y i j h.choose else 1
  have edge (i j : V) (h : E i j) (g : V → ℝ)
      (he : ∀ a, X i j a = g i * Y i j a * g j) : label i j = g i * g j := by
    simp only [label, dite_eq_left h, he]
    rw [div_eq_iff h.choose_spec]
    ring
  have loc : ∀ t : Finset V, t.card ≤ 2*r+1 → ∃ g : V → ℝ,
      (∀ i, g i * g i = 1) ∧ ∀ i ∈ t, ∀ j ∈ t, E i j → label i j = g i * g j := by
    intro t ht
    obtain ⟨g,hg,h⟩ := hlocal _ ht
    exact ⟨g,hg,fun i hi j hj he => edge i j he g (h i hi j hj)⟩
  obtain ⟨K,g,hK,hsize,hg,h⟩ := keep_sign E label hε hN loc s
  refine ⟨K,hK,hsize,g,hg,?_⟩
  intro i hi j hj a
  have hr : 0 < r := by
    by_contra! hr
    rw [show r=0 by omega,pow_zero] at hN
    have hp : (1:ℝ) ≤ Fintype.card V := by
      exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩))
    linarith
  have hc : ({i,j} : Finset V).card ≤ 2*r+1 := by
    have h := card_insert_le i ({j} : Finset V)
    rw [card_singleton] at h
    omega
  obtain ⟨d,_,hd⟩ := hlocal _ hc
  have hd' := hd i (by simp) j (by simp)
  rw [hd' a, mul_right_comm, mul_right_comm (g i)]
  by_cases ha : Y i j a = 0
  · simp [ha]
  have he : E i j := ⟨a,ha⟩
  rw [← edge i j he d hd',h i hi j hj he]

theorem common_entropy {X Y : V → V → I → ℝ}
    {H J : Finset V → ℝ} (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hN : (Fintype.card V : ℝ) < (1+ε)^r)
    (hlocal : ∀ t : Finset V, t.card ≤ 2*r+1 → CommonSigns X Y t)
    (hinv : ∀ t, CommonSigns X Y t → H t = J t) (s : Finset V) :
    (1+ε)*|H s - J s| ≤ 2*C*ε*s.card := by
  refine small_boundary_gap hH hJ hC hε ?_ s
  intro t
  obtain ⟨K,hK,hsize,h⟩ := common_subset hε hN hlocal t
  exact ⟨K,hK,hsize,hinv K h⟩

theorem exponential_barrier {X Y : V → V → I → ℝ}
    {H J : Finset V → ℝ} (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 < C) (hδ : 0 < δ)
    (hlocal : ∀ t : Finset V, t.card ≤ 2*r+1 → CommonSigns X Y t)
    (hinv : ∀ t, CommonSigns X Y t → H t = J t) (s : Finset V) (hs : 0 < s.card)
    (hgap : δ*s.card ≤ |H s - J s|) :
    (1+δ/(2*C))^r ≤ (Fintype.card V : ℝ) :=
  size_bound hC (by exact_mod_cast hs) hδ hgap
    (fun _ hε hN => common_entropy hH hJ hC.le hε hN hlocal hinv s)

section Shear

open Photon
variable {B A : Matrix V V ℝ}

def blocks (M : Matrix V V ℝ) (i j : V) (b : Bool) := if b then (M^2) i j else M i j

theorem switch_blocks (s : Finset V) :
    Switch A B s ↔ CommonSigns (blocks A) (blocks B) s := by
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨g,hg,fun i hi j hj b => ?_⟩
    cases b
    · exact (h i hi j hj).1
    · exact (h i hi j hj).2
  · rintro ⟨g,hg,h⟩
    exact ⟨g,hg,fun i hi j hj => ⟨h i hi j hj false,h i hi j hj true⟩⟩

def modeSum (A : Matrix V V ℝ) (f : ℝ → ℝ) (s : Finset V) := ((shearModes A s).map f).sum

theorem shear_barrier (f : ℝ → ℝ)
    (hA : OneSite (modeSum A f) C) (hB : OneSite (modeSum B f) C)
    (hC : 0 < C) (hδ : 0 < δ)
    (hlocal : ∀ t : Finset V, t.card ≤ 2*r+1 → Switch A B t)
    (s : Finset V) (hs : 0 < s.card)
    (hgap : δ*s.card ≤ |modeSum A f s - modeSum B f s|) :
    (1+δ/(2*C))^r ≤ (Fintype.card V : ℝ) := by
  apply exponential_barrier hA hB hC hδ
    (fun t ht => (switch_blocks t).mp (hlocal t ht)) _ s hs hgap
  intro t ht
  unfold modeSum
  rw [((switch_blocks t).mpr ht).modes]

end Shear
end SpectralGap
end
#print axioms SpectralGap.common_subset
#print axioms SpectralGap.exponential_barrier
#print axioms SpectralGap.shear_barrier
