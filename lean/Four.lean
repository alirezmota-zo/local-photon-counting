import BlockDet

/-! Four settings suffice to test a determinant against every direct
sum of symmetric two by two matrices of determinant one. -/
noncomputable section
namespace SpectralGap.Optics
open Matrix BlockDet Finset
structure Probe where
  a : ℝ
  b : ℝ
  c : ℝ
  pure : a*c - b^2 = 1

def identity : Probe := ⟨1,0,1,by norm_num⟩
def horiz : Probe := ⟨2,0,1/2,by norm_num⟩
def vert : Probe := ⟨1/2,0,2,by norm_num⟩
def tilt : Probe := ⟨5/4,3/4,5/4,by norm_num⟩

def Standard (d : Probe) := d = identity ∨ d = horiz ∨ d = vert ∨ d = tilt

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Square (V : Type*) := Matrix (V ⊕ V) (V ⊕ V) ℝ

def testBlock (d : V → Probe) : Square V :=
  fromBlocks (diagonal fun i => (d i).a) (diagonal fun i => (d i).b)
    (diagonal fun i => (d i).b) (diagonal fun i => (d i).c)

def Four (A B : Square V) :=
  ∀ d : V → Probe, (∀ i, Standard (d i)) → (A + testBlock d).det = (B + testBlock d).det

def site (i : V) (d : Probe) : Square V :=
  addBlock 0 (Sum.inl i) (Sum.inr i) d.a d.b d.c

omit [Fintype V] in
lemma test_update (d : V → Probe) (i : V) (p : Probe) :
    testBlock (Function.update d i p) = testBlock d - site i (d i) + site i p := by
  ext x y
  rcases x with x|x <;> rcases y with y|y <;>
    by_cases hi : x = i <;> by_cases hj : y = i <;>
    simp [site,addBlock,testBlock,diagonal_apply,Function.update_apply,
      hi,hj,Ne.symm]

lemma affine (A : Square V) (d : V → Probe) (i : V) :
    ∃ R P Q S : ℝ, ∀ p : Probe,
      (A + testBlock (Function.update d i p)).det = R + P*p.a + Q*p.b + S*p.c := by
  let M := A + (testBlock d - site i (d i))
  obtain ⟨r,b,c,e,u,h⟩ := block_det M (Sum.inl i) (Sum.inr i) (by simp)
  refine ⟨r+u,b,c,e,fun p => ?_⟩
  rw [test_update, ← add_assoc]
  change (M + site i p).det = _
  have he : M + site i p = addBlock M (Sum.inl i) (Sum.inr i) p.a p.b p.c := by
    simp only [site,addBlock,← add_assoc,add_zero]
  rw [he,h,p.pure]
  ring

lemma extrapolate (A B : Square V) (d : V → Probe) (i : V)
    (h : ∀ p, Standard p →
      (A + testBlock (Function.update d i p)).det =
      (B + testBlock (Function.update d i p)).det) (p : Probe) :
    (A + testBlock (Function.update d i p)).det =
    (B + testBlock (Function.update d i p)).det := by
  obtain ⟨r,a,b,c,hu⟩ := affine A d i
  obtain ⟨s,x,y,z,hv⟩ := affine B d i
  simp only [hu,hv] at h ⊢
  have e₁ := h identity (Or.inl rfl)
  have e₂ := h horiz (by simp [Standard])
  have e₃ := h vert (by simp [Standard])
  have e₄ := h tilt (by simp [Standard])
  simp only [identity,horiz,vert,tilt] at e₁ e₂ e₃ e₄
  rw [show r=s by linarith, show a=x by linarith, show b=y by linarith, show c=z by linarith]

theorem Four.all {A B : Square V} (h : Four A B) (d : V → Probe) :
    (A + testBlock d).det = (B + testBlock d).det := by
  suffices hn : ∀ s : Finset V, ∀ f : V → Probe, (∀ i ∉ s, Standard (f i)) →
      (A + testBlock f).det = (B + testBlock f).det from hn univ d (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun f hf => h f (fun i => hf i (by simp))
  | @insert i s _ ih =>
    intro f hf
    have hu : ∀ p, Standard p →
        (A + testBlock (Function.update f i p)).det =
        (B + testBlock (Function.update f i p)).det := by
      intro p hp
      apply ih
      intro j hj
      by_cases he : j=i
      · simpa [he] using hp
      rw [Function.update_of_ne he]
      exact hf j (by simp [he,hj])
    simpa using extrapolate A B f i hu (f i)

end SpectralGap.Optics
end
#print axioms SpectralGap.Optics.Four.all
