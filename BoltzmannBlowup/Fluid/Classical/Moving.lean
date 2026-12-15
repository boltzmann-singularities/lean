module

public import BoltzmannBlowup.Fluid.Classical.Initial

/-!
# Propagation of all commuting derivatives

Section 5, `eq:control`. The parameters range over a whole family of
simultaneous similarity transformations. Since the lower-order products
are controlled at the previous orders, the clock can be chosen once per
order, uniformly in the approximation index and in the transformation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- A uniform bound on the derivative of a moving pullback on one time slice. -/
def Moving (ε T t : ℝ) (P : Gas) (a : Motion) (m : ℕ) (D : ℝ) : Prop :=
  ∀ x v, ‖iteratedFDeriv ℝ m
    ((moving a ε T t x).pull (Function.uncurry (P t)) v) 0‖ ≤ D * weight ε T t x v

variable {ε T S C M t D A : ℝ} {F : Gas} {g : ℕ → Gas} {a : Motion} {m : ℕ}

/-- Moving bounds are monotone in the constant. -/
theorem Moving.enlarge {P : Gas} (h : Moving ε T t P a m A) (had : A ≤ D) :
    Moving ε T t P a m D :=
  fun x v => (h x v).trans (mul_le_mul_of_nonneg_right had (weight_pos ..).le)

/-- Reformulation in the notation of the product estimate. -/
theorem Moving.control {P : Gas} (h : Moving ε T t P a m D) (x : Vel) :
    Controlled (moving a ε T t x) (Function.uncurry (P t)) (weight ε T t x) m D 1 := by
  intro v
  rw [one_pow,mul_one]
  exact h x v

namespace Scheme

variable (q : Scheme ε T S F)

/-- One step of the induction in a fixed moving frame. -/
private theorem moving_step (hT : 0 ≤ T) (h : Estimates ε T S C)
    (hm : 0 < m) (hA : 0 ≤ A) (hD : A ≤ D)
    (hg : ∀ j, Moving ε T 0 (q.g j) a m D)
    (n : ℕ) (ha : ∀ i < m, ∀ s ∈ Icc 0 S, Moving ε T s (q.P n) a i A)
    {K : ℝ} (hK : K = multiplier ε C m A)
    (hi : ∀ s ∈ Icc 0 S, Moving ε T s (q.P n) a m (D * Mild.clock T K s))
    (ht : t ∈ Icc 0 S) :
    Moving ε T t (q.P (n+1)) a m (D * Mild.clock T K t) := by
  intro x v
  have hK' : 0 ≤ K := hK.symm ▸ multiplier_nonneg ε m hA h.pos.le
  let W := weight ε T t x v
  have hfree : ‖iteratedFDeriv ℝ m ((moving a ε T t x).pull
      (Function.uncurry (free ε (q.g (q.index n)) t)) v) 0‖ ≤ D * W := by
    rw [moving_free]
    have hh := hg (q.index n) (freeX ε (-t) x v) v
    rw [weight_initial] at hh
    exact hh
  have hd (s : ℝ) : A ≤ D * Mild.clock T K s :=
    hD.trans (le_mul_of_one_le_right (hA.trans hD) (Mild.clock_one hK' T s))
  have hint : ‖iteratedFDeriv ℝ m ((moving a ε T t x).pull (Function.uncurry
      (Mild.transportIntegral ε (q.rhs n) t)) v) 0‖ ≤ D * W * (Mild.clock T K t - 1) := by
    rw [← integral_budget hT ht.1]
    apply moving_bound (q.rhs_slab n) ht a ε T x v m (budget_integrable ht.1 (D * W) T K)
    intro s hs
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    let y := freeX ε (s-t) x v
    refine (q.rhs_derivative h hs' n hm hA (hd s) zero_le_one
      (fun i hi => (ha i hi s hs').control y) ((hi s hs').control y) v).trans_eq ?_
    unfold y W increment
    rw [weight_flight, hK]
    ring
  exact (q.derivative_add n m ht (moving a ε T t x) v).trans
    ((add_le_add hfree hint).trans_eq (by unfold W; ring))

/-- The entire sequence obeys uniform bounds for all commuting derivatives. -/
theorem moving_bound_all (hT : 0 ≤ T) (h : Estimates ε T S C) (hM : 1 ≤ M) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : Motion), a.Tame k M → ∀ n, ∀ t ∈ Icc 0 S,
      Moving ε T t (q.P n) a k D := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨B,hB,hb⟩ := q.strong hT h
      refine ⟨B,zero_le_one.trans hB,fun a _ n t ht x v => ?_⟩
      rw [norm_iteratedFDeriv_zero,View.pull_zero,Real.norm_eq_abs]
      simpa only [moving, a.A_zero, a.b_zero, ContinuousLinearMap.id_apply, smul_zero, sub_zero,
        Function.uncurry] using hb n t ht x v
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨B,hB,hb⟩ := common_bound (m := k-1) (fun i hi => ih i (by omega))
    obtain ⟨L,hL,hl⟩ := q.data.moving k hM
    have hB' := zero_le_one.trans hB
    let D := B + L
    have hD : B ≤ D := le_add_of_nonneg_right hL
    have hD' := hB'.trans hD
    let K := multiplier ε C k B
    have hK : 0 ≤ K := multiplier_nonneg ε k hB' h.pos.le
    refine ⟨D * Mild.clock T K S,mul_nonneg hD' (Mild.clock_pos ..).le,fun a ha => ?_⟩
    have hg (j : ℕ) : Moving ε T 0 (q.g j) a k D :=
      Moving.enlarge (hl j a ha) (le_add_of_nonneg_left hB')
    have hlow (n i : ℕ) (hi : i < k) (s : ℝ) (hs : s ∈ Icc 0 S) :
        Moving ε T s (q.P n) a i B := by
      obtain ⟨A,hA,_,hh⟩ := hb i (by omega)
      exact (hh a (ha.mono hi.le) n s hs).enlarge hA
    have hstep (n : ℕ) : ∀ t ∈ Icc 0 S,
        Moving ε T t (q.P n) a k (D * Mild.clock T K t) := by
      induction n with
      | zero =>
        intro t _ x v
        have he : (moving a ε T t x).pull (Function.uncurry (q.P 0 t)) v = 0 := by
          funext p
          simp [q.zero,View.pull,Function.uncurry]
        rw [he,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
        exact mul_nonneg (mul_nonneg hD' (Mild.clock_pos ..).le) (weight_pos ..).le
      | succ n hin =>
        exact fun _ ht => q.moving_step hT h hk' hB' hD hg n (hlow n) rfl hin ht
    exact fun n t ht => (hstep n t ht).enlarge
      (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) hD')

end Scheme
end BoltzmannBlowup.Fluid.Classical
