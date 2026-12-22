import Vacuum

/-!
# Recovering the fourth probe from three positive Schur determinants

Horizontal and vertical settings give the difference of the two
diagonal entries. Their average compared with the tilted setting
gives the off-diagonal entry. The common positive determinant
prefactor cancels, and positivity fixes the remaining diagonal shift.
-/

noncomputable section
namespace SpectralGap.Optics
open Finset

def Three (p : Probe) : Prop := p = horiz ∨ p = vert ∨ p = tilt

private theorem three_step {a b c x y z u : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hu : 0 < u)
    (h : ∀ p : Probe, Three p →
      u * ((a+p.a)*(c+p.c)-(b+p.b)^2) =
      u * ((x+p.a)*(z+p.c)-(y+p.b)^2)) :
    a = x ∧ b = y ∧ c = z := by
  have e₁ := mul_left_cancel₀ hu.ne' (h horiz (by simp [Three]))
  have e₂ := mul_left_cancel₀ hu.ne' (h vert (by simp [Three]))
  have e₃ := mul_left_cancel₀ hu.ne' (h tilt (by simp [Three]))
  simp only [horiz,vert,tilt] at e₁ e₂ e₃
  have hb : b = y := by linarith
  have hd : c-z = a-x := by linarith
  rw [hb] at e₁
  have he : (a-x)*(c+x+5/2) = 0 := by
    linear_combination e₁ - (x+2)*hd
  have ha : a = x := sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_right (by positivity))
  exact ⟨ha,hb,by linarith⟩

/-- A common positive prefactor for the two single-site determinant
formulas propagates equality from the three settings to all four.
Only the other sites need to remain at standard probes. -/
theorem three_extend {V : Type*} [Fintype V] [DecidableEq V]
    (f g : (V → Probe) → ℝ)
    (h : ∀ d, (∀ i, Three (d i)) → f d = g d)
    (hs : ∀ (d : V → Probe), (∀ i, Standard (d i)) → ∀ i,
      ∃ a b c x y z u : ℝ, 0 < a ∧ 0 < c ∧ 0 < x ∧ 0 < z ∧ 0 < u ∧
        ∀ p : Probe,
          f (Function.update d i p) = u*((a+p.a)*(c+p.c)-(b+p.b)^2) ∧
          g (Function.update d i p) = u*((x+p.a)*(z+p.c)-(y+p.b)^2)) :
    ∀ d, (∀ i, Standard (d i)) → f d = g d := by
  suffices ht : ∀ s : Finset V, ∀ d : V → Probe,
      (∀ i, Standard (d i)) → (∀ i ∉ s, Three (d i)) → f d = g d from
    fun d hd => ht univ d hd (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun d _ h₃ => h d (fun i => h₃ i (by simp))
  | @insert i s _ ih =>
    intro d hd h₃
    obtain ⟨a,b,c,x,y,z,u,_,hc,hx,_,hu,he⟩ := hs d hd i
    have test (p : Probe) (hp : Three p) :
        u*((a+p.a)*(c+p.c)-(b+p.b)^2) = u*((x+p.a)*(z+p.c)-(y+p.b)^2) := by
      rw [← (he p).1, ← (he p).2]
      apply ih
      · intro j
        by_cases hij : j = i
        · rw [hij, Function.update_self]
          exact Or.inr hp
        rw [Function.update_of_ne hij]
        exact hd j
      · intro j hj
        by_cases hij : j = i
        · rwa [hij, Function.update_self]
        rw [Function.update_of_ne hij]
        exact h₃ j (by simp [hij,hj])
    obtain ⟨rfl,rfl,rfl⟩ := three_step hc hx hu test
    simpa using (he (d i)).1.trans (he (d i)).2.symm

end SpectralGap.Optics
end

#print axioms SpectralGap.Optics.three_extend
