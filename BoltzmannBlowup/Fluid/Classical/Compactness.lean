module

public import BoltzmannBlowup.Fluid.Classical.Limit
public import BoltzmannBlowup.Fluid.Classical.Ordinary
public import BoltzmannBlowup.Fluid.Classical.Picard

/-!
# Convergence of every phase derivative

Section 5, `eq:control`. On bounded sets the ordinary derivative estimates
give a uniform quadratic Taylor bound for each jet of the Picard sequence.
The limit inherits them at all orders, with joint continuity in time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T S C : ℝ} {F : Gas}

namespace Scheme

variable (q : Scheme ε T S F)

/-- The ordinary derivative estimate is uniform on each bounded set. -/
theorem compact_bound (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (h : Estimates ε T S C)
    (m : ℕ) (R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      ‖z‖ ≤ R → ‖jet m (q.P n) t z‖ ≤ A := by
  obtain ⟨D,hD,hd⟩ := q.ordinary_all hε hS hST h m
  refine ⟨D * (1 + |R|)^m * 2,by positivity,?_⟩
  intro n t ht z hz
  have hb := (bracket_le z.1).trans (add_le_add (le_refl (1 : ℝ))
    ((norm_fst_le z).trans (hz.trans (le_abs_self _))))
  have hw := (weight_le ε T t z.1 z.2).trans (Gain.envelope_le_two ..)
  refine (hd n t ht z.1 z.2).trans ?_
  have := bracket_pos z.1
  have := weight_pos ε T t z.1 z.2
  gcongr

/-- The same bounds give uniform Taylor remainders on the unit ball
around each point of a bounded set. -/
theorem taylor_bound (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (h : Estimates ε T S C)
    (m : ℕ) (R : ℝ) : ∃ A B : ℝ, ∀ n, ∀ t ∈ Icc 0 S, ∀ z : Phase, ‖z‖ ≤ R →
      ‖fderiv ℝ (jet m (q.P n) t) z‖ ≤ A ∧
      Quadratic (jet m (q.P n) t) (fderiv ℝ (jet m (q.P n) t) z) z B := by
  obtain ⟨A,_,ha⟩ := q.compact_bound hε hS hST h (m+1) R
  obtain ⟨B,hB,hb⟩ := q.compact_bound hε hS hST h (m+2) (R+1)
  refine ⟨A,B,?_⟩
  intro n t ht z hz
  have hs (k : ℕ) : Differentiable ℝ (jet k (q.P n) t) :=
    ((q.slab n).smooth t ht).differentiable_iteratedFDeriv (m := k)
      (by exact_mod_cast WithTop.coe_lt_top k)
  constructor
  · rw [jet,norm_fderiv_iteratedFDeriv]
    exact ha n t ht z hz
  refine Quadratic.of_second (hs m) (hs (m+1)) fderiv_iteratedFDeriv hB ?_
  · intro y hy
    rw [jet,norm_fderiv_iteratedFDeriv]
    apply hb n t ht
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    have ha := (norm_le_norm_sub_add y z).trans (add_le_add hy hz)
    rwa [add_comm] at ha

/-- Pointwise convergence of the smooth approximating functions. -/
theorem tendsto_value {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    Tendsto (fun n => q.P n t z.1 z.2) atTop (𝓝 (F t z.1 z.2)) := by
  refine Metric.tendsto_nhds.mpr (fun η hη => ?_)
  filter_upwards [q.approx (η/2) (half_pos hη)] with n hn
  rw [Real.dist_eq]
  exact (hn t ht z.1 z.2).trans_lt (half_lt_self hη)

/-- Simultaneous pointwise convergence and joint continuity of every jet. -/
theorem jets (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (h : Estimates ε T S C)
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 S ×ˢ univ))
    (m : ℕ) :
    ContinuousOn (Function.uncurry (jet m F)) (Icc 0 S ×ˢ univ) ∧
    ∀ t ∈ Icc 0 S, ∀ z, Tendsto (fun n => jet m (q.P n) t z) atTop (𝓝 (jet m F t z)) := by
  induction m with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ Phase ℝ).symm
    simp only [Function.uncurry,jet,iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ⟨e.continuous.comp_continuousOn hc, fun t ht z =>
      (e.continuous.tendsto _).comp (q.tendsto_value ht z)⟩
  | succ m ih =>
    have : FiniteDimensional ℝ (Phase [×m]→L[ℝ] ℝ) := finite_jet m
    obtain ⟨_,hp,hd⟩ := partial_limit (g := fun n => jet m (q.P n)) ih.1 ih.2
      (q.taylor_bound hε hS hST h m)
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Phase) ℝ).symm
    simp only [jet,iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact ⟨e.continuous.comp_continuousOn hd, fun t ht z =>
      (e.continuous.tendsto _).comp (hp t ht z)⟩

include q in
/-- Smoothness and every uniform estimate for the limit on a closed slab. -/
theorem regular (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (h : Estimates ε T S C)
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 S ×ˢ univ)) :
    (∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (Function.uncurry (F t))) ∧
    (∀ m : ℕ, ContinuousOn (Function.uncurry (jet m F)) (Icc 0 S ×ˢ univ)) ∧
    ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 S, Ordinary ε T t F m D := by
  have hj := q.jets hε hS hST h hc
  refine ⟨?_,fun m => (hj m).1,?_⟩
  · intro t ht
    have hd (m : ℕ) : Differentiable ℝ (jet m F t) := by
      have : FiniteDimensional ℝ (Phase [×m]→L[ℝ] ℝ) := finite_jet m
      exact (partial_limit (g := fun n => jet m (q.P n)) (hj m).1 (hj m).2
        (q.taylor_bound hε hS hST h m)).1 t ht
    exact contDiff_iff_continuous_differentiable.mpr
      ⟨fun m _ => (hd m).continuous, fun m _ => hd m⟩
  · intro m
    obtain ⟨D,hD,hd⟩ := q.ordinary_all hε hS hST h m
    exact ⟨D,hD,fun t ht x v => le_of_tendsto ((hj m).2 t ht (x,v)).norm
      (Eventually.of_forall fun n => hd n t ht x v)⟩

end Scheme

end BoltzmannBlowup.Fluid.Classical
