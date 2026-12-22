import VonUpper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Entropy under a counting-function discrepancy bound

The second-kind Chebyshev polynomial provides a one-sided approximation of the
logarithmic derivative. Its residual separates into two elementary kernels,
one in the mode and one in the thermal integral variable.
-/

noncomputable section
namespace GaussianLoops.Tilt.Winding
open Polynomial Polynomial.Chebyshev Set

private def u (m : ℕ) (t : ℝ) := (U ℝ m).eval t

private lemma lower (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (m+1:ℝ) * (1 + m*(m+2)*t/3) ≤ u m (1+t) ∧
    1 + (m+1:ℝ)*(m+2)*t ≤ u (m+1) (1+t) - u m (1+t) := by
  induction m with
  | zero =>
    norm_num [u]
    linarith
  | succ m ih =>
    obtain ⟨h,g⟩ := ih
    have e : u (m+1+1) (1+t) =
        2*(1+t)*u (m+1) (1+t) - u m (1+t) := by
      change u (m+2) _ = _
      simp only [u, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, U_add_two,
        eval_sub, eval_mul, eval_X, eval_ofNat]
    push_cast
    have a : (m:ℝ) + 2 ≤ u (m+1) (1+t) := by
      have p : 0 ≤ (m+1:ℝ)*(m*(m+2)*t/3) := by positivity
      have q : 0 ≤ (m+1:ℝ)*(m+2)*t := by positivity
      linarith
    constructor
    · linarith
    · linarith [mul_le_mul_of_nonneg_left a ht]

private lemma lower_sqrt (m : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : s^2 ≤ t) :
    (m+1:ℝ) * (1 + m*s) / 2 ≤ u m (1+t) := by
  apply le_trans _ (lower m t ht).1
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (2*(m:ℝ)*s-3), mul_le_mul_of_nonneg_left hs
    (sq_nonneg (m:ℝ)), mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht]

private lemma upper (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    |u m t| ≤ (m:ℝ)+1 := by
  induction m with
  | zero => simp [u]
  | succ m ih =>
    have tc : |(T ℝ ((m:ℤ)+1)).eval t| ≤ 1 := by
      have h := T_real_cos (Real.arccos t) ((m:ℤ)+1)
      rw [Real.cos_arccos (by linarith) hl] at h
      rw [h]
      exact Real.abs_cos_le_one _
    simp only [u, Nat.cast_add, Nat.cast_one, U_eq_X_mul_U_add_T, eval_add, eval_mul,
      eval_X]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_of_nonneg ht]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hl).trans ih) tc

private lemma upper_sqrt (m : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1)
    (hs : s^2 = 1-t) :
    |u m t| * (1 + m*s) ≤ 2*((m:ℝ)+1) := by
  have h := U_real_cos (Real.arccos t) (m:ℤ)
  have e := Real.sin_sq_add_cos_sq (Real.arccos t)
  rw [Real.cos_arccos (by linarith) hl] at h e
  have b : (u m t * Real.sin (Real.arccos t)) ^ 2 ≤ 1 := by
    rw [u, h]
    nlinarith [Real.sin_sq_add_cos_sq ((((m:ℤ):ℝ)+1) * Real.arccos t)]
  have v : |u m t| * s ≤ 1 := by
    have h' : s^2 ≤ Real.sin (Real.arccos t)^2 := by nlinarith
    have b' : (|u m t| * s)^2 ≤ 1 := by
      rw [mul_pow, sq_abs]
      rw [mul_pow] at b
      exact (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans b
    nlinarith [sq_nonneg (|u m t| * s - 1)]
  linarith [upper m ht hl, mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) m)]


private def kernel (m : ℕ) (L : ℝ) :=
  ((U ℝ m).comp (1 - C L⁻¹ * (X - 1))) ^ 2

private lemma kernel_eval (m : ℕ) (L y : ℝ) :
    (kernel m L).eval y = u m (1-(y-1)/L)^2 := by
  simp [kernel, eval_comp, u, div_eq_mul_inv, mul_comm]

private lemma kernel_degree (m : ℕ) (L : ℝ) :
    (kernel m L).natDegree ≤ 2*m := by
  have hp : (1 - C L⁻¹ * (X - 1) : ℝ[X]).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (by simp)
  rw [kernel, natDegree_pow, natDegree_comp, natDegree_U_natCast]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left m hp).trans (by simp))

private lemma kernel_lower (m : ℕ) {L x : ℝ} (hL : 1 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    (((m+1:ℝ) * (1 + (m/Real.sqrt L)*Real.sqrt (1-x))) / 2)^2 ≤
      (kernel m L).eval (x^2) := by
  have p : 0 < L := by linarith
  have q : 0 < 1-x := by linarith [hx.2]
  have h : 0 ≤ (1-x^2)/L := div_nonneg (by nlinarith [hx.1, hx.2]) p.le
  have s : (Real.sqrt (1-x)/Real.sqrt L)^2 ≤ (1-x^2)/L := by
    rw [div_pow, Real.sq_sqrt q.le, Real.sq_sqrt p.le]
    exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) p.le
  rw [kernel_eval, show 1-(x^2-1)/L = 1+(1-x^2)/L by ring]
  have a := lower_sqrt m h s
  rw [show (m:ℝ)/Real.sqrt L * Real.sqrt (1-x) =
      m*(Real.sqrt (1-x)/Real.sqrt L) by ring]
  exact pow_le_pow_left₀ (by positivity) a 2

private lemma kernel_pos (m : ℕ) {L x : ℝ} (hL : 1 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < (kernel m L).eval (x^2) :=
  lt_of_lt_of_le (by positivity) (kernel_lower m hL hx)

private lemma kernel_upper (m : ℕ) {L y : ℝ} (hL : 1 ≤ L) (hy : y ∈ Icc (1:ℝ) L) :
    (kernel m L).eval y * (1 + (m/Real.sqrt L)*Real.sqrt (y-1))^2 ≤
      (2*((m:ℝ)+1))^2 := by
  have p : 0 < L := by linarith
  have q : 0 ≤ y-1 := by linarith [hy.1]
  have h : 0 ≤ 1-(y-1)/L := by
    rw [sub_nonneg, div_le_iff₀ p]; linarith [hy.2]
  have g : 1-(y-1)/L ≤ 1 := sub_le_self _ (div_nonneg q p.le)
  have s : (Real.sqrt (y-1)/Real.sqrt L)^2 = 1-(1-(y-1)/L) := by
    rw [div_pow, Real.sq_sqrt q, Real.sq_sqrt p.le, sub_sub_cancel]
  rw [kernel_eval, ← sq_abs, ← mul_pow,
    show (m:ℝ)/Real.sqrt L * Real.sqrt (y-1) =
      m*(Real.sqrt (y-1)/Real.sqrt L) by ring]
  exact pow_le_pow_left₀ (by positivity) (upper_sqrt m h g s) 2

private def bell (r z : ℝ) := 1 / (Real.sqrt z * (1+r*Real.sqrt z)^2)

private lemma residual_bound {m : ℕ} {L x y : ℝ} (hL : 1 ≤ L)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (1:ℝ) L) :
    (kernel m L).eval y / ((kernel m L).eval (x^2) * (y-x^2)) ≤
      16 * bell (m/Real.sqrt L) (1-x) * bell (m/Real.sqrt L) (y-1) := by
  have h : 0 < 1-x := by linarith [hx.2]
  have g : 0 < y-1 := by linarith [hy.1]
  have b : 0 < y-x^2 := by nlinarith [hy.1, hx.1, hx.2]
  have k := kernel_pos m hL hx
  have w : Real.sqrt (1-x) * Real.sqrt (y-1) ≤ y-x^2 := by
    nlinarith [Real.sq_sqrt h.le, Real.sq_sqrt g.le,
      sq_nonneg (Real.sqrt (1-x) - Real.sqrt (y-1)), hx.1, hx.2, hy.1]
  let r := (m:ℝ)/Real.sqrt L
  have e : 0 ≤ r := by unfold r; positivity
  have a := kernel_upper m hL (Ioo_subset_Icc_self hy)
  have c := kernel_lower m hL hx
  have h1 : (kernel m L).eval y * (1+r*Real.sqrt (y-1))^2 *
      (1+r*Real.sqrt (1-x))^2 ≤ 16*(kernel m L).eval (x^2) := by
    dsimp only [r]
    linarith [mul_le_mul_of_nonneg_right a (sq_nonneg (1 + m/Real.sqrt L * Real.sqrt (1-x)))]
  have h2 := (mul_le_mul_of_nonneg_right h1
      (show 0 ≤ Real.sqrt (1-x) * Real.sqrt (y-1) by positivity)).trans
    (mul_le_mul_of_nonneg_left w (by positivity))
  change _ ≤ 16 * bell r (1-x) * bell r (y-1)
  unfold bell
  field_simp
  linarith

private def primitive (p : ℝ[X]) (n : ℕ) (y : ℝ) :=
  ∑ i ∈ Finset.range n, (p.coeff i / ((i:ℝ)+1)) * y^(i+1)

private lemma primitive_diff {p : ℝ[X]} {n : ℕ} (h : p.natDegree < n) (y : ℝ) :
    HasDerivAt (primitive p n) (p.eval y) y := by
  rw [eval_eq_sum_range' h]
  apply HasDerivAt.fun_sum
  intro i _
  have d := ((hasDerivAt_id' y).pow (i+1)).const_mul (p.coeff i / ((i:ℝ)+1))
  convert! d using 1
  push_cast
  field_simp

private lemma approx {m : ℕ} {L x : ℝ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ p : ℝ[X], p.natDegree < 2*m ∧ ∀ y : ℝ,
      (y-x^2) * p.eval y = 1 - (kernel m L).eval y / (kernel m L).eval (x^2) := by
  let f := (1 - C ((kernel m L).eval (x^2))⁻¹ * kernel m L)
  have hd : X - C (x^2) ∣ f := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, f, (kernel_pos m hL hx).ne']
  obtain ⟨p,hp⟩ := hd
  refine ⟨p, ?_, ?_⟩
  · by_cases h : p = 0
    · simp [h]; omega
    have he : f.natDegree ≤ 2*m := by
      unfold f
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (kernel_degree _ _)))
    rw [hp, natDegree_mul (X_sub_C_ne_zero _) h, natDegree_X_sub_C] at he
    omega
  · intro y
    have e := congrArg (eval y) hp.symm
    simpa [f, div_eq_mul_inv, mul_comm] using e

private def arc (r z : ℝ) := 2 / (r * (1+r*Real.sqrt z))

private lemma arc_cont {r : ℝ} (hr : 0 < r) : Continuous (arc r) := by
  unfold arc
  exact continuous_const.div (by fun_prop) (by intro z; positivity)

private lemma arc_diff {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    HasDerivAt (arc r) (-bell r z) z := by
  have h := hasDerivAt_const z (2:ℝ)
  have d := h.div ((((Real.hasDerivAt_sqrt hz.ne').const_mul r).const_add 1).const_mul r)
    (by positivity)
  convert! d using 1
  unfold bell
  field_simp
  ring

private lemma bound_monotone {g g' : ℝ → ℝ} {L A r : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hr : 0 < r) (hc : ContinuousOn g (Icc 1 L))
    (hd : ∀ y ∈ Ioo (1:ℝ) L, HasDerivAt g (g' y) y)
    (hb : ∀ y ∈ Ioo (1:ℝ) L, 0 ≤ g' y ∧ g' y ≤ A * bell r (y-1)) :
    MonotoneOn g (Icc 1 L) ∧ g L - g 1 ≤ A * (2/r) := by
  constructor
  · exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 L) hc
      (fun y hy => (hd y (by rwa [interior_Icc] at hy)).hasDerivWithinAt)
      (fun y hy => (hb y (by rwa [interior_Icc] at hy)).1)
  · have e : MonotoneOn (fun y => -A * arc r (y-1) - g y) (Icc 1 L) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => -A * -bell r (y-1) - g' y)
        (convex_Icc 1 L)
      · apply ContinuousOn.sub _ hc
        exact (continuous_const.mul ((arc_cont hr).comp
          (continuous_id'.sub continuous_const))).continuousOn
      · intro y hy
        rw [interior_Icc] at hy
        have d := (arc_diff hr (sub_pos.mpr hy.1)).comp y ((hasDerivAt_id' y).sub_const 1)
        rw [mul_one] at d
        exact ((d.const_mul (-A)).fun_sub (hd y hy)).hasDerivWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        linarith [(hb y hy).2]
    have h := e (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL
    have u : 0 ≤ A * arc r (L-1) := by unfold arc; positivity
    dsimp only at h
    rw [show arc r (1-1) = 2/r by simp [arc]] at h
    linarith

private lemma log_approx {m : ℕ} {L x : ℝ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ p : ℝ[X], let g := fun y => Real.log (y-x^2) - primitive p (2*m) y
                MonotoneOn g (Icc 1 L) ∧
                g L - g 1 ≤ 16 * bell (m/Real.sqrt L) (1-x) * (2/(m/Real.sqrt L)) := by
  obtain ⟨p,hp,he⟩ := approx hm hL hx
  have a : 0 < (m:ℝ) := by exact_mod_cast hm
  have b : 0 < L := by linarith
  have pos (y : ℝ) (hy : 1 ≤ y) : 0 < y-x^2 := by nlinarith [hx.1,hx.2]
  have k := kernel_pos m hL hx
  refine ⟨p, ?_⟩
  apply bound_monotone (g' := fun y =>
    (kernel m L).eval y / ((kernel m L).eval (x^2) * (y-x^2))) hL
    (by unfold bell; positivity) (by positivity)
  · apply ContinuousOn.sub
    · exact (continuous_id'.sub continuous_const).continuousOn.log
        fun y hy => (pos y hy.1).ne'
    · exact (continuous_iff_continuousAt.mpr fun y => (primitive_diff hp y).continuousAt).continuousOn
  · intro y hy
    have t := pos y hy.1.le
    have d := (((hasDerivAt_id' y).sub_const (x^2)).log t.ne').fun_sub (primitive_diff hp y)
    convert! d using 1
    field_simp
    have h := he y
    field_simp at h
    linarith
  · intro y hy
    refine ⟨?_, residual_bound hL hx hy⟩
    have t := pos y hy.1.le
    rw [kernel_eval m L y]
    positivity

private lemma log_bound {m : ℕ} {L x D : ℝ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hD : 0 ≤ D) (hx : x ∈ Ioo (0:ℝ) 1) {a b : Multiset ℝ}
    (he : ∀ j ≤ 2*m, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum)
    (hd : ∀ g : ℝ → ℝ, MonotoneOn g (Icc 1 L) →
      |(a.map g).sum - (b.map g).sum| ≤ D * (g L - g 1)) :
    |(a.map (fun y => Real.log (y-x^2))).sum - (b.map (fun y => Real.log (y-x^2))).sum| ≤
      D * (16 * bell (m/Real.sqrt L) (1-x) * (2/(m/Real.sqrt L))) := by
  obtain ⟨p,hg,hb⟩ := log_approx hm hL hx
  have e : (a.map (primitive p (2*m))).sum = (b.map (primitive p (2*m))).sum := by
    unfold primitive
    simp only [Multiset.sum_map_sum, Multiset.sum_map_mul_left]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he (i+1) (Finset.mem_range.mp hi)]
  have h := (hd _ hg).trans (mul_le_mul_of_nonneg_left hb hD)
  rw [Multiset.sum_map_sub, Multiset.sum_map_sub, e, sub_sub_sub_cancel_right] at h
  exact h

/- The same endpoint primitive as in VonUpper, here with its constant retained. -/
private def logPrim (u : ℝ) := u * Real.log u - u

private lemma logPrim_diff {u : ℝ} (hu : 0 < u) :
    HasDerivAt logPrim (Real.log u) u := by
  simpa [logPrim] using! (Real.hasDerivAt_mul_log hu.ne').fun_sub (hasDerivAt_id' u)

private def prim (y : ℝ) := fun x : ℝ =>
  (logPrim (Real.sqrt y + x) - logPrim (Real.sqrt y - x)) / 2

private lemma prim_cont (y : ℝ) : Continuous (prim y) := by
  have h : Continuous logPrim := Real.continuous_mul_log.sub continuous_id
  exact ((h.comp (continuous_const.add continuous_id)).sub
    (h.comp (continuous_const.sub continuous_id))).div_const _

private lemma prim_diff {y x : ℝ} (hy : 1 ≤ y) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (prim y) (Real.log (y-x^2)/2) x := by
  let s := Real.sqrt y
  have hs : s^2 = y := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg y]
  have hp : 0 < s + x := by linarith [hx.1]
  have hm : 0 < s - x := by linarith [hx.2]
  have h₁ := (logPrim_diff hp).comp x ((hasDerivAt_id' x).const_add s)
  have h₂ := (logPrim_diff hm).comp x ((hasDerivAt_id' x).const_sub s)
  rw [show y - x^2 = (s + x) * (s - x) by rw [← hs]; ring, Real.log_mul hp.ne' hm.ne']
  simpa [prim, Function.comp_def, s] using! (h₁.sub h₂).div_const 2

private lemma prim_end (y : ℝ) : prim y 1 = thermal y + (Real.log 2 - 1) := by
  have h (u : ℝ) : u/2 * Real.log (u/2) = (u*Real.log u - u*Real.log 2)/2 := by
    by_cases hu : u = 0
    · simp [hu]
    rw [Real.log_div hu (by norm_num)]
    ring
  unfold prim logPrim thermal
  rw [h, h]
  ring

private lemma endpoint_compare {F G f g : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hfd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (f x) x)
    (hgd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt G (g x) x)
    (hbound : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ g x) :
    |F 1 - F 0| ≤ G 1 - G 0 := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (fun x => G x - F x) (fun x => g x - f x)
    zero_lt_one (hG.sub hF).continuousOn (fun x hx => (hgd x hx).fun_sub (hfd x hx))
  obtain ⟨y,hy,h'⟩ := exists_hasDerivAt_eq_slope (fun x => G x + F x) (fun x => g x + f x)
    zero_lt_one (hG.add hF).continuousOn (fun x hx => (hgd x hx).fun_add (hfd x hx))
  simp only [sub_zero, div_one] at h h'
  have hu := (abs_le.mp (hbound x hx)).2
  have hl := (abs_le.mp (hbound y hy)).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩


private def full (a : Multiset ℝ) := fun x : ℝ => (a.map (fun y => prim y x)).sum

private lemma full_zero (a : Multiset ℝ) : full a 0 = 0 := by
  simp [full, prim]

private lemma full_one (a : Multiset ℝ) :
    full a 1 = (a.map thermal).sum + a.card * (Real.log 2 - 1) := by
  simp [full, prim_end, Multiset.sum_map_add]

private lemma full_cont (a : Multiset ℝ) : Continuous (full a) := by
  unfold full
  induction a using Multiset.induction_on with
  | empty => simp [continuous_const]
  | @cons y a ih =>
    simpa only [Multiset.map_cons, Multiset.sum_cons, Pi.add_def] using (prim_cont y).add ih

private lemma full_diff {a : Multiset ℝ} (ha : ∀ y ∈ a, 1 ≤ y)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (full a) ((a.map fun y => Real.log (y-x^2)).sum / 2) x := by
  unfold full
  induction a using Multiset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @cons y a ih =>
    have d := prim_diff (ha y (Multiset.mem_cons_self _ _)) hx
    have d' := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
    simpa only [Multiset.map_cons, Multiset.sum_cons, add_div] using! d.fun_add d'

/-- A bound using discrepancy on bounded monotone test functions.
Power sums must agree only through order 2m. -/
theorem thermal_discrepancy {a b : Multiset ℝ} {L D : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hD : 0 ≤ D) (hc : a.card = b.card)
    (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ L) (hb : ∀ y ∈ b, 1 ≤ y ∧ y ≤ L)
    (he : ∀ j ≤ 2*m, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum)
    (hd : ∀ g : ℝ → ℝ, MonotoneOn g (Icc 1 L) →
      |(a.map g).sum - (b.map g).sum| ≤ D * (g L - g 1)) :
    |(a.map thermal).sum - (b.map thermal).sum| ≤ 32*D*L/(m:ℝ)^2 := by
  let r := (m:ℝ)/Real.sqrt L
  have a₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have b₀ : 0 < L := by linarith
  have hr : 0 < r := by unfold r; positivity
  let F := fun x : ℝ => full a x - full b x
  let G := fun x : ℝ => (16*D/r) * arc r (1-x)
  let f := fun x : ℝ => (a.map (fun y => Real.log (y-x^2))).sum / 2 -
    (b.map (fun y => Real.log (y-x^2))).sum / 2
  let g := fun x : ℝ => (16*D/r) * bell r (1-x)
  have hF : Continuous F := (full_cont a).sub (full_cont b)
  have hG : Continuous G :=
    continuous_const.mul ((arc_cont hr).comp (continuous_const.sub continuous_id'))
  have hfd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (f x) x :=
    (full_diff (fun y hy => (ha y hy).1) hx).fun_sub
      (full_diff (fun y hy => (hb y hy).1) hx)
  have hgd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt G (g x) x := by
    have d := (arc_diff hr (sub_pos.mpr hx.2)).comp x ((hasDerivAt_id' x).const_sub 1)
    rw [neg_mul_neg, mul_one] at d
    exact d.const_mul (16*D/r)
  have hbound (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : |f x| ≤ g x := by
    have h := log_bound hm hL hD hx he hd
    unfold f g
    rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    apply (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold r
    exact le_of_eq (by ring)
  have hu := endpoint_compare hF hG hfd hgd hbound
  simp only [F, full_zero, full_one, hc, sub_zero, add_sub_add_right_eq_sub] at hu
  have h0 : 0 ≤ G 0 := by unfold G arc; positivity
  apply hu.trans
  apply (sub_le_self _ h0).trans
  unfold G arc r
  rw [sub_self, Real.sqrt_zero, mul_zero, add_zero, mul_one]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt b₀.le]
  ring

private lemma clipped_sum {g : ℝ → ℝ} {L t : ℝ} {s : Finset ℝ}
    (hg : MonotoneOn g (Icc 1 L)) (hL : 1 ≤ L)
    (ht : t ∈ Icc (1:ℝ) L) (hs : ∀ z ∈ s, z ≤ t)
    (a : Multiset ℝ) (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ L)
    (he : ∀ y ∈ a, g y < g L → y ∈ s) :
    (a.map g).sum = (a.map (fun y => min (g t) (g y))).sum +
      ((a.card:ℝ) - (a.filter (fun y => y ≤ t)).card) * (g L - g t) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons y a ih =>
    have hy := ha y (Multiset.mem_cons_self _ _)
    specialize ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
      (fun z hz => he z (Multiset.mem_cons_of_mem hz))
    by_cases h : y ≤ t
    · have eq := min_eq_right (hg hy ht h)
      simp [Multiset.filter_cons_of_pos, h, eq, ih]
      ring
    · have h' : g y = g L := by
        refine (hg hy (right_mem_Icc.mpr hL) hy.2).antisymm (le_of_not_gt ?_)
        exact fun u => h (hs y (he y (Multiset.mem_cons_self _ _) u))
      have eq := min_eq_left (hg ht (right_mem_Icc.mpr hL) ht.2)
      simp [Multiset.filter_cons_of_neg, h, h', eq, ih]
      ring

/-- On a finite support, counting-function discrepancy controls every monotone
test. Strip off the top step of the function and iterate. -/
theorem cdf_mono {a b : Multiset ℝ} {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hc : a.card = b.card) (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ L) (hb : ∀ y ∈ b, 1 ≤ y ∧ y ≤ L)
    (hd : ∀ t : ℝ, |(((a.filter (fun y => y ≤ t)).card : ℝ) -
      (b.filter (fun y => y ≤ t)).card)| ≤ D)
    (g : ℝ → ℝ) (hg : MonotoneOn g (Icc 1 L)) :
    |(a.map g).sum - (b.map g).sum| ≤ D * (g L - g 1) := by
  suffices h : ∀ s : Finset ℝ, (∀ z ∈ s, z ∈ Icc 1 L) →
      ∀ f : ℝ → ℝ, MonotoneOn f (Icc 1 L) →
      (∀ y ∈ a, f y < f L → y ∈ s) → (∀ y ∈ b, f y < f L → y ∈ s) →
      |(a.map f).sum - (b.map f).sum| ≤ D * (f L - f 1) by
    refine h (a+b).toFinset ?_ g hg
      (fun _ hy _ => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hy)))
      (fun _ hy _ => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hy)))
    intro z hz
    rw [Multiset.mem_toFinset, Multiset.mem_add] at hz
    exact hz.elim (ha z) (hb z)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs f hf hA hB
    by_cases hn : s.Nonempty
    · let t := s.max' hn
      have ht := hs t (s.max'_mem hn)
      have hmax (z : ℝ) (hz : z ∈ s) : z ≤ t := s.le_max' z hz
      have hl := hf ht (right_mem_Icc.mpr hL) ht.2
      have hu := hf (left_mem_Icc.mpr hL) ht ht.1
      let v := fun y => min (f t) (f y)
      have hvt : v L = f t := min_eq_left hl
      have hvb : v 1 = f 1 := min_eq_right hu
      have hmem (y : ℝ) (hv : v y < v L) : y ≠ t ∧ f y < f L := by
        rw [hvt] at hv
        unfold v at hv
        rw [min_lt_iff] at hv
        have hy := hv.resolve_left (lt_irrefl _)
        exact ⟨fun eq => (ne_of_lt hy) (congrArg f eq), hy.trans_le hl⟩
      have e := ih (s.erase t) (Finset.erase_ssubset (s.max'_mem hn))
        (fun z hz => hs z (Finset.mem_of_mem_erase hz)) v
        (fun _ hu _ hw h => min_le_min le_rfl (hf hu hw h))
        (fun y hy h => Finset.mem_erase.mpr ⟨(hmem y h).1, hA y hy (hmem y h).2⟩)
        (fun y hy h => Finset.mem_erase.mpr ⟨(hmem y h).1, hB y hy (hmem y h).2⟩)
      rw [hvt,hvb] at e
      rw [clipped_sum hf hL ht hmax a ha hA, clipped_sum hf hL ht hmax b hb hB, hc]
      unfold v at e
      rw [abs_le] at e
      have q' := mul_le_mul_of_nonneg_right (abs_le.mp (hd t)).1 (sub_nonneg.mpr hl)
      have q'' := mul_le_mul_of_nonneg_right (abs_le.mp (hd t)).2 (sub_nonneg.mpr hl)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hconst (z : Multiset ℝ) (hz : ∀ y ∈ z, 1 ≤ y ∧ y ≤ L)
          (h : ∀ y ∈ z, f y < f L → y ∈ s) :
          (z.map f).sum = z.card * f L := by
        have hv : z.map f = z.map (fun _ => f L) := by
          apply Multiset.map_congr rfl
          intro y hy
          refine (hf (hz y hy) (right_mem_Icc.mpr hL) (hz y hy).2).antisymm (le_of_not_gt ?_)
          exact fun he => hn ⟨y,h y hy he⟩
        simp [hv]
      rw [hconst a ha hA, hconst b hb hB, hc, sub_self, abs_zero]
      exact mul_nonneg hD (sub_nonneg.mpr
        (hf (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL))

/-- Absolute entropy discrepancy for matched moments and two bounded CDFs. -/
theorem thermal_cdf_bound {a b : Multiset ℝ} {L D : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hD : 0 ≤ D) (hc : a.card = b.card)
    (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ L) (hb : ∀ y ∈ b, 1 ≤ y ∧ y ≤ L)
    (he : ∀ j ≤ 2*m, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum)
    (hd : ∀ t : ℝ, |(((a.filter (fun y => y ≤ t)).card : ℝ) -
      (b.filter (fun y => y ≤ t)).card)| ≤ D) :
    |(a.map thermal).sum - (b.map thermal).sum| ≤ 32*D*L/(m:ℝ)^2 :=
  thermal_discrepancy hm hL hD hc ha hb he (cdf_mono hL hD hc ha hb hd)

end GaussianLoops.Tilt.Winding
end

#print axioms GaussianLoops.Tilt.Winding.thermal_cdf_bound
