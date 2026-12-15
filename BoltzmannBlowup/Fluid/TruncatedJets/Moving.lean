module

public import BoltzmannBlowup.Fluid.TruncatedJets.Families

/-!
# Common estimates in a moving frame

§5.2, `eq:control`. Uniformly in the upper truncation, a simultaneous translation,
rotation and dilation obeys the differentiated kinetic equation. The
estimates here hold for every family of similarity transformations whose
parameter jets and Jacobian jets are bounded through the prescribed order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Fluid.Classical
namespace BoltzmannBlowup.Fluid.TruncatedJets


namespace Family

variable {ε T S B C A D L t : ℝ} {F : Gas} {P : ℕ → Gas}
  {a : Motion} {m : ℕ} (p : Family ε T S B F P)

private theorem moving_step (hT : 0 ≤ T) (h : Estimates ε T S C)
    (j n : ℕ) (hm : 0 < m) (hA : 0 ≤ A) (hD : A ≤ D) (hg : Moving ε T 0 (P j) a m D)
    (ha : ∀ i < m, ∀ s ∈ Icc 0 S, Moving ε T s ((p.q j).P n) a i A)
    {K : ℝ} (hK : K = multiplier ε C m A)
    (hi : ∀ s ∈ Icc 0 S, Moving ε T s ((p.q j).P n) a m (D * Mild.clock T K s))
    (ht : t ∈ Icc 0 S) :
    Moving ε T t ((p.q j).P (n+1)) a m (D * Mild.clock T K t) := by
  intro x v
  have hK' : 0 ≤ K := hK.symm ▸ multiplier_nonneg ε m hA h.pos.le
  let W := Classical.weight ε T t x v
  have he := (p.q j).derivative_add n m ht (moving a ε T t x) v
  rw [p.initial,moving_free] at he
  have hf := hg (freeX ε (-t) x v) v
  rw [weight_initial] at hf
  have hd (s : ℝ) : A ≤ D * Mild.clock T K s :=
    hD.trans (le_mul_of_one_le_right (hA.trans hD) (Mild.clock_one hK' T s))
  have hh : ‖iteratedFDeriv ℝ m ((moving a ε T t x).pull (Function.uncurry
      (Mild.transportIntegral ε ((p.q j).rhs n) t)) v) 0‖ ≤ D * W * (Mild.clock T K t - 1) := by
    rw [← integral_budget hT ht.1]
    apply moving_bound ((p.q j).rhs_slab n) ht a ε T x v m (budget_integrable ht.1 (D * W) T K)
    intro s hs
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    let y := freeX ε (s-t) x v
    refine ((p.q j).rhs_derivative h hs' n hm hA (hd s) zero_le_one
      (fun i hi => (ha i hi s hs').control y) ((hi s hs').control y) v).trans_eq ?_
    unfold y W increment
    rw [Classical.weight_flight,hK]
    ring
  exact he.trans ((add_le_add hf hh).trans_eq (by unfold W; ring))

/-- Simultaneous estimate in every controlled moving frame, uniform in the exact
truncation and the index of smooth approximation. -/
theorem motions (hT : 0 ≤ T) (h : Estimates ε T S C) (hL : 1 ≤ L) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : Motion), a.Tame k L → ∀ j n, ∀ t ∈ Icc 0 S,
      Moving ε T t ((p.q j).P n) a k D := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨A,hA,ha⟩ := p.strong hT h
      refine ⟨A,hA,fun a _ j n t ht x v => ?_⟩
      rw [norm_iteratedFDeriv_zero,View.pull_zero,Real.norm_eq_abs]
      simpa only [moving, a.A_zero, a.b_zero, ContinuousLinearMap.id_apply, smul_zero, sub_zero,
        Function.uncurry] using ha j n t ht x v
    obtain ⟨A,hA,ha⟩ := common_bound (m := k-1) (fun i hi => ih i (by omega))
    obtain ⟨R,hR,hr⟩ := p.data.moving k hL
    have hA' := zero_le_one.trans hA
    let D := A + R
    have hD : A ≤ D := le_add_of_nonneg_right hR
    have hD' := hA'.trans hD
    let K := multiplier ε C k A
    have hK : 0 ≤ K := multiplier_nonneg ε k hA' h.pos.le
    refine ⟨D * Mild.clock T K S,mul_nonneg hD' (Mild.clock_pos ..).le,fun a htame j => ?_⟩
    have hg : Moving ε T 0 (P j) a k D :=
      Moving.enlarge (hr j a htame) (le_add_of_nonneg_left hA')
    have hlow (n i : ℕ) (hi : i < k) (s : ℝ) (hs : s ∈ Icc 0 S) :
        Moving ε T s ((p.q j).P n) a i A := by
      obtain ⟨E,hE,_,he⟩ := ha i (by omega)
      exact (he a (htame.mono hi.le) j n s hs).enlarge hE
    have hstep (n : ℕ) : ∀ t ∈ Icc 0 S,
        Moving ε T t ((p.q j).P n) a k (D * Mild.clock T K t) := by
      induction n with
      | zero =>
        intro t _ x v
        have he : (moving a ε T t x).pull (Function.uncurry ((p.q j).P 0 t)) v = 0 := by
          funext u
          simp [Scheme.zero,View.pull,Function.uncurry]
        rw [he,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
        exact mul_nonneg (mul_nonneg hD' (Mild.clock_pos ..).le) (Classical.weight_pos ..).le
      | succ n hin =>
        exact fun _ ht => p.moving_step hT h j n (Nat.pos_of_ne_zero hk) hA' hD hg
          (hlow n) rfl hin ht
    exact fun n t ht => (hstep n t ht).enlarge
      (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) hD')

/-- In the exterior the motion chart realizes ordinary phase translations, with
no loss in the position variable. -/
theorem exterior (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (h : Estimates ε T S C)
    {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j n, ∀ t ∈ Icc 0 S, ∀ x v,
      c * bracket v ≤ ‖Y ε T t x v‖ →
      ‖jet m ((p.q j).P n) t (x,v)‖ ≤ D * Classical.weight ε T t x v := by
  obtain ⟨L,hL,hl⟩ := exterior_chart hε hc T m
  obtain ⟨A,hA,ha⟩ := common_bound (m := m)
    (fun i _ => p.motions (hS.trans hST.le) h hL i)
  have hL' := zero_le_one.trans hL
  have hA' := zero_le_one.trans hA
  refine ⟨2 ^ m * (L * A),by positivity,fun j n t ht x v hY => ?_⟩
  obtain ⟨a,hat,hi,he⟩ := hl t ⟨ht.1,ht.2.trans_lt hST⟩ x v hY
  refine (ordinary_from_motion (((p.q j).slab n).smooth t ht) he hi
    (D := A * Classical.weight ε T t x v) ?_).trans_eq (by ring)
  intro i him
  obtain ⟨E,hE,_,hb⟩ := ha i him
  exact (hb a (hat.mono him) j n t ht).enlarge hE x v

end Family

end BoltzmannBlowup.Fluid.TruncatedJets
