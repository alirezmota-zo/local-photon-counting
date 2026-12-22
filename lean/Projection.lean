import Minors
import SignBarrier
import Mathlib.Algebra.Polynomial.Roots

/-!
# A single choice of signs for all quadrature directions

For each choice of directions the scalar principal minors recover the
projected covariance up to signs. Restricting the equations to lines
shows that one of the finitely many assignments works simultaneously
for every projection. Polarization then gives each entire 2×2 block.
-/

noncomputable section
namespace SpectralGap
open Finset Photon Minors

variable {V : Type*}

/-- Covariance of x-position plus a site-dependent multiple of momentum. -/
def quad (A : Cov V) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => A (false,i) (false,j) + x i*A (true,i) (false,j) +
    x j*A (false,i) (true,j) + x i*x j*A (true,i) (true,j)

def entries (A : Cov V) (i j : V) (p : Bool × Bool) :=
  A (p.1,i) (p.2,j)

theorem quad_symm {A : Cov V} (hA : A.IsSymm) (x : V → ℝ) :
    (quad A x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [quad, Matrix.of_apply]
  rw [hA.apply (false,i) (false,j), hA.apply (false,i) (true,j),
    hA.apply (true,i) (false,j), hA.apply (true,i) (true,j)]
  ring

/-- A finite cover by sets closed under interpolation on an infinite
subset of a line must contain the entire space as one member. -/
private lemma finite_cover {T G : Type*} [Finite G] (s : Finset G)
    (P : G → (T → ℝ) → Prop)
    (hl : ∀ g (x y : T → ℝ) (S : Set ℝ), S.Infinite →
      (∀ t ∈ S, P g (fun i => x i + t*(y i - x i))) → P g x ∧ P g y)
    (hc : ∀ x, ∃ g ∈ s, P g x) :
    ∃ g, ∀ x, P g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg,_⟩ := hc (fun _ => 0)
    exact (notMem_empty g hg).elim
  | @insert g s _ ih =>
    by_cases hg : ∀ y, P g y
    · exact ⟨g,hg⟩
    obtain ⟨y,hy⟩ := not_forall.mp hg
    apply ih
    intro x
    choose f hf h using fun t : ℝ => hc (fun i => x i + t*(y i - x i))
    obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber f
    have hS := Set.infinite_coe_iff.mp hb
    have he := hl b x y _ hS (fun t ht => by
      have heq : f t = b := ht
      exact heq ▸ h t)
    obtain ⟨t,ht⟩ := hS.nonempty
    have heq : f t = b := ht
    have hmem : b ∈ insert g s := heq ▸ hf t
    refine ⟨b,?_,he.1⟩
    rcases mem_insert.mp hmem with rfl|hb'
    · exact (hy he.2).elim
    exact hb'

private lemma interpolate {A B : Cov V} {a b : ℝ} {i j : V} (x y : V → ℝ)
    (S : Set ℝ) (hS : S.Infinite)
    (h : ∀ t ∈ S, quad A (fun k => x k + t*(y k - x k)) i j =
      a * quad B (fun k => x k + t*(y k - x k)) i j * b) :
    quad A x i j = a * quad B x i j * b ∧ quad A y i j = a * quad B y i j * b := by
  let l := fun k => Polynomial.C (x k) + Polynomial.X * Polynomial.C (y k - x k)
  let q := fun M : Cov V =>
    Polynomial.C (M (false,i) (false,j)) + l i * Polynomial.C (M (true,i) (false,j)) +
    l j * Polynomial.C (M (false,i) (true,j)) +
    l i * l j * Polynomial.C (M (true,i) (true,j))
  have hq (M : Cov V) (t : ℝ) :
      (q M).eval t = quad M (fun k => x k + t*(y k - x k)) i j := by
    simp [quad,q,l]
  have he : q A = Polynomial.C a * q B * Polynomial.C b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hS.mono
    intro t ht
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, hq]
    exact h t ht
  have eq (t : ℝ) := congrArg (Polynomial.eval t) he
  have h₀ := eq 0
  have h₁ := eq 1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hq, zero_mul, add_zero, one_mul,
    add_sub_cancel] at h₀ h₁
  exact ⟨h₀,h₁⟩

private lemma recover_entries [DecidableEq V] {A B : Cov V} (hA : A.IsSymm) (hB : B.IsSymm)
    {i j : V} {a b : ℝ} (h : ∀ x, quad A x i j = a * quad B x i j * b)
    (p : Bool × Bool) : entries A i j p = a * entries B i j p * b := by
  have h₀ := h (fun _ => 0)
  have h₁ := h (fun _ => 1)
  have h₂ := h (fun _ => -1)
  simp only [quad,Matrix.of_apply,zero_mul,add_zero] at h₀ h₁ h₂
  have hc : A (true,i) (false,j) = a * B (true,i) (false,j) * b := by
    by_cases hij : i = j
    · subst j
      rw [hA.apply (false,i) (true,i), hB.apply (false,i) (true,i)] at h₁ h₂ ⊢
      linear_combination (h₁ - h₂)/4
    · have hi := h (fun u => if u = i then 1 else 0)
      simp only [quad, Matrix.of_apply, ↓reduceIte, Ne.symm hij] at hi
      linear_combination hi - h₀
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> unfold entries
  · exact h₀
  · linear_combination (h₁ - h₂)/2 - hc
  · exact hc
  · linear_combination (h₁ + h₂)/2 - h₀

private def choiceSign (b : Bool) : ℝ := if b then 1 else -1

variable [DecidableEq V] [Fintype V] {A B : Cov V}

theorem projected_signs (hA : A.IsSymm) (hB : B.IsSymm) {s : Finset V}
    (h : ∀ x : V → ℝ, ∀ t ⊆ s, principal (quad A x) t = principal (quad B x) t) :
    CommonSigns (entries A) (entries B) s := by
  let P := fun (g : V → Bool) (x : V → ℝ) =>
    ∀ i ∈ s, ∀ j ∈ s, quad A x i j = choiceSign (g i) * quad B x i j * choiceSign (g j)
  have hc (x : V → ℝ) : ∃ g ∈ (univ : Finset (V → Bool)), P g x := by
    obtain ⟨d,hd,he⟩ := principal_signs s (quad_symm hA x) (quad_symm hB x) (h x)
    let g := fun i => decide (d i = 1)
    have hg (i : V) : choiceSign (g i) = d i := by
      rcases mul_self_eq_one_iff.mp (hd i) with h' | h' <;> norm_num [choiceSign,g,h']
    refine ⟨g,mem_univ _,fun i hi j hj => ?_⟩
    rw [hg,hg]
    exact he i hi j hj
  have hl (g : V → Bool) (x y : V → ℝ) (S : Set ℝ) (hS : S.Infinite)
      (he : ∀ t ∈ S, P g (fun i => x i + t*(y i - x i))) : P g x ∧ P g y := by
    have hpair (i : V) (hi : i ∈ s) (j : V) (hj : j ∈ s) :=
      interpolate x y S hS (fun t ht => he t ht i hi j hj)
    exact ⟨fun i hi j hj => (hpair i hi j hj).1, fun i hi j hj => (hpair i hi j hj).2⟩
  obtain ⟨g,hg⟩ := finite_cover univ P hl hc
  refine ⟨fun i => choiceSign (g i),?_,fun i hi j hj =>
    recover_entries hA hB (fun x => hg x i hi j hj)⟩
  intro i
  cases h' : g i <;> norm_num [choiceSign,h']

theorem projection_barrier {r : ℕ} {C δ : ℝ} {H J : Finset V → ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hH : OneSite H C) (hJ : OneSite J C)
    (hC : 0 < C) (hδ : 0 < δ)
    (hlocal : ∀ s : Finset V, s.card ≤ 2*r+1 →
      ∀ x : V → ℝ, ∀ t ⊆ s, principal (quad A x) t = principal (quad B x) t)
    (hinv : ∀ t, CommonSigns (entries A) (entries B) t → H t = J t)
    (s : Finset V) (hs : 0 < s.card)
    (hgap : δ*s.card ≤ |H s - J s|) :
    (1+δ/(2*C))^r ≤ (Fintype.card V : ℝ) :=
  exponential_barrier hH hJ hC hδ (fun t ht => projected_signs hA hB (hlocal t ht))
    hinv s hs hgap

end SpectralGap
end

#print axioms SpectralGap.projected_signs
#print axioms SpectralGap.projection_barrier
