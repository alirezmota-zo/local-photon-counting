import Projection
import OpticalLimit

/-! # Four local vacuum probes and the size barrier
The Gaussian overlap formula and positivity of the determinants are
inputs for interpreting the finite-matrix theorem. -/
noncomputable section
namespace SpectralGap.Optics
open Matrix Finset Minors Photon
variable {V : Type*} [DecidableEq V] [Fintype V] {A B : Cov V} {k r : ℕ}

def view (A : Cov V) (s : Finset V) : Square ↥s :=
  let f : ↥s ⊕ ↥s → Bool × V := Sum.elim (fun i => (false,i.val)) (fun i => (true,i.val))
  A.submatrix f f

def probes (A B : Cov V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s.card ≤ k → Four (view A s) (view B s)

def vacuum (A : Cov V) (s : Finset V) (d : ↥s → Probe) : ℝ :=
  2 ^ s.card / Real.sqrt (view A s + testBlock d).det

def valid (A : Cov V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s.card ≤ k → ∀ d : ↥s → Probe, (∀ i, Standard (d i)) →
    0 < (view A s + testBlock d).det

def sameVacuum (A B : Cov V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s.card ≤ k → ∀ d : ↥s → Probe, (∀ i, Standard (d i)) →
    vacuum A s d = vacuum B s d

omit [Fintype V] in
theorem vacuum_iff (ha : valid A k) (hb : valid B k) :
    sameVacuum A B k ↔ probes A B k := by
  constructor
  · intro h s hs d hd
    have hp := ha s hs d hd
    have hq := hb s hs d hd
    have eq := h s hs d hd
    unfold vacuum at eq
    have h' := (div_eq_div_iff (Real.sqrt_pos.mpr hp).ne' (Real.sqrt_pos.mpr hq).ne').mp eq
    have e := mul_left_cancel₀ (by positivity : (2:ℝ)^s.card ≠ 0) h'
    have e' := congrArg (fun u : ℝ => u^2) e
    simpa only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le] using e'.symm
  · intro h s hs d hd
    rw [vacuum,vacuum,h s hs d hd]

omit [Fintype V] in
theorem probes.project {s : Finset V} (h : probes A B k) (hs : s.card ≤ k) (x : V → ℝ) :
    principal (quad A x) s = principal (quad B x) s :=
  (h s hs).limit (fun i => x i.val)

theorem probes.signs (ha : A.IsSymm) (hb : B.IsSymm) (h : probes A B k)
    (s : Finset V) (hs : s.card ≤ k) : CommonSigns (entries A) (entries B) s :=
  projected_signs ha hb (fun x _ ht => h.project ((card_le_card ht).trans hs) x)

omit [Fintype V] in
theorem signs_probes (h : ∀ s : Finset V, s.card ≤ k → CommonSigns (entries A) (entries B) s) :
    probes A B k := by
  intro s hs d _
  obtain ⟨g,hg,he⟩ := h s hs
  let f : ↥s ⊕ ↥s → ℝ := Sum.elim (fun i => g i.val) (fun i => g i.val)
  let D := diagonal f
  have ht (i) : f i * f i = 1 := by cases i <;> exact hg _
  have hi : D * D = 1 := by simp [D,diagonal_mul_diagonal,ht]
  have hv : view A s = D * view B s * D := by
    ext i j
    unfold D
    rw [mul_diagonal, diagonal_mul]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact he i.val i.property j.val j.property (false,false)
      | inr j => exact he i.val i.property j.val j.property (false,true)
    | inr i =>
      cases j with
      | inl j => exact he i.val i.property j.val j.property (true,false)
      | inr j => exact he i.val i.property j.val j.property (true,true)
  have hd : D * testBlock d * D = testBlock d := by
    ext i j
    unfold D
    rw [mul_diagonal,diagonal_mul]
    rcases i with i|i <;> rcases j with j|j <;> by_cases eq : i = j <;>
      simp [testBlock,f,eq] <;> rw [mul_right_comm, hg, one_mul]
  have hdet := congrArg Matrix.det hi
  rw [det_mul,det_one] at hdet
  have hat : view A s + testBlock d = D * (view B s + testBlock d) * D := by
    rw [Matrix.mul_add,Matrix.add_mul,hd,hv]
  rw [hat,det_mul,det_mul,mul_right_comm D.det,hdet,one_mul]

theorem four_characterization (ha : A.IsSymm) (hb : B.IsSymm) (va : valid A k) (vb : valid B k) :
    sameVacuum A B k ↔ ∀ s : Finset V, s.card ≤ k → CommonSigns (entries A) (entries B) s :=
  (vacuum_iff va vb).trans ⟨probes.signs ha hb,signs_probes⟩

theorem four_barrier {C δ : ℝ} {H J : Finset V → ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm) (va : valid A k) (vb : valid B k)
    (hH : OneSite H C) (hJ : OneSite J C) (hC : 0 < C) (hδ : 0 < δ)
    (hr : 2*r+1 ≤ k) (hdata : sameVacuum A B k)
    (hinv : ∀ t, CommonSigns (entries A) (entries B) t → H t = J t)
    (s : Finset V) (hs : 0 < s.card) (hgap : δ*s.card ≤ |H s - J s|) :
    (1+δ/(2*C))^r ≤ (Fintype.card V : ℝ) :=
  exponential_barrier hH hJ hC hδ
    (fun t ht => (four_characterization ha hb va vb).mp hdata t (ht.trans hr))
    hinv s hs hgap

end SpectralGap.Optics
end
#print axioms SpectralGap.Optics.four_characterization
#print axioms SpectralGap.Optics.four_barrier
