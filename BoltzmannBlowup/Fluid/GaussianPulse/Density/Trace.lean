module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Global
public import BoltzmannBlowup.Fluid.GaussianPulse.Moments

/-!
# Continuity and recentered values in the bounded branch

The Gaussian series in `eq:pulse` has a genuine terminal velocity
integral at positive density exponent. Angular decay gives a uniformly
summable envelope for its values, yielding joint continuity. Together with
the derivative limit this supplies the free part of the local $W^{1,3}$
statement in `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {d T ε : ℝ} {n : ℕ}

/-- Each packet mass is jointly continuous in time and space. -/
theorem term_continuous (hn : (S.P n).K₀ ≤ speed n) (d T : ℝ) :
    Continuous (fun p : ℝ × Vel => term S d T p.1 n p.2) := by
  let f (p : ℝ × Vel) := sample S d n (clock T p.1 n) (sc n 1 • p.2)
  have hc : ContDiff ℝ ∞ (Function.uncurry f) := by
    refine (profile_smooth hn d).comp (f := fun q : (ℝ × Vel) × Vel =>
      (sc n 1 • q.1.2 + clock T q.1.1 n • (speed n • q.2),speed n • q.2)) ?_
    unfold clock
    fun_prop
  have hk := isCompact_closedBall (0:Vel) 4
  have he : (fun p : ℝ × Vel => term S d T p.1 n p.2) =
      fun p => (speed n ^ 3) • ∫ w in Metric.closedBall (0:Vel) 4, f p w := by
    funext p
    rw [term,mass_normalized,Pi.smul_apply,(sample_good hn d _).average_eq]
  rw [he]
  exact (hc.parametric_integral (μ := volume) hk
    (Subset.refl _) hk.measure_ne_top).continuous.const_smul (speed n ^ 3)

private theorem shell_integrable (hn : (S.P n).K₀ ≤ speed n) (hε : 0 < ε)
    (d T t : ℝ) (x : Vel) : Integrable (shell ε T S d n t x) := by
  have hs {f : Vel → Vel → ℝ} (hf : Continuous (Function.uncurry f)) : Continuous (f x) :=
    hf.comp (show Continuous (fun v : Vel => (x,v)) by fun_prop)
  have hc := hs (shell_smooth hn ε T d t).continuous
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0:Vel) (4 * velocity ε n)) (fun v hv => ?_))
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  exact not_ne_iff.mp fun h => hv (shell_velocity_support hε hn h).2

/-- At a positive density exponent the series of velocity integrals
converges to the density even at the focus and at all later times. -/
theorem SpatialBounds.trace (h : SpatialBounds S d) (hS : Slow S) (hε : 0 < ε)
    (hd : 0 < d) (hd' : d ≤ 1/128) (T : ℝ) :
    ∀ᶠ N in atTop, Continuous (Function.uncurry (rho (series ε T S d N))) ∧
      ∀ t x, HasSum (fun j => term S d T t (N+j) x) (rho (series ε T S d N) t x) := by
  obtain ⟨C,hC,hu⟩ := h.term_rate 0
  obtain ⟨M,hM⟩ := eventually_atTop.1 (((admissible S).and hu).and (shell_dominated hS hε hd'))
  filter_upwards [eventually_ge_atTop M] with N hN
  have hs (j : ℕ) := hM (N+j) (hN.trans (Nat.le_add_right N j))
  have hb (j : ℕ) (t : ℝ) (x : Vel) : ‖term S d T t (N+j) x‖ ≤ C * sc (N+j) (-d) := by
    have h₁ := (hs j).1.2 T t x
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,zero_sub] at h₁
    refine h₁.trans (mul_le_of_le_one_right (mul_nonneg hC.le (sc_nonneg _ _)) ?_)
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (one_le_bracket (sc (N+j) 1 • x)) (by norm_num : (-2:ℝ) ≤ 0)
  have hsum : Summable (fun j => C * sc (N+j) (-d)) :=
    ((summable_sc (neg_lt_zero.mpr hd)).comp_injective
      (show Function.Injective (fun j => N+j) from fun _ _ h' => Nat.add_left_cancel h')).mul_left C
  have he (t : ℝ) (x : Vel) :
      HasSum (fun j => term S d T t (N+j) x) (rho (series ε T S d N) t x) := by
    let f (j : ℕ) := shell ε T S d (N+j) t x
    have hh (j : ℕ) : (∫ v, f j v) = term S d T t (N+j) x :=
      rho_shell hε T S d (N+j) t x
    have hi (j : ℕ) : Integrable (f j) := shell_integrable (hs j).1.1 hε d T t x
    have ha : Summable (fun j => ∫ v, ‖f j v‖) := by
      refine hsum.of_norm_bounded (fun j => ?_)
      have hj (v : Vel) : ‖f j v‖ = f j v := Real.norm_of_nonneg ((hs j).2 t T x v).1
      simp only [hj,hh]
      exact hb j t x
    have hk := hasSum_integral_of_summable_integral_norm hi ha
    simp only [hh] at hk
    exact hk
  refine ⟨?_,he⟩
  rw [show Function.uncurry (rho (series ε T S d N)) =
      (fun p : ℝ × Vel => ∑' j, term S d T p.1 (N+j) p.2) from
    funext fun p => (he p.1 p.2).tsum_eq.symm]
  exact continuous_tsum (fun j => term_continuous (hs j).1.1 d T) hsum
    (fun j p => hb j p.1 p.2)

/-- Recentring a jointly continuous density yields the value at the
terminal centre uniformly on every ball. -/
theorem recentered_uniform {H : Gas} (hc : Continuous (Function.uncurry (rho H)))
    (T R : ℝ) : TendstoUniformlyOn (fun t x => rho H t (ell T t • x))
      (fun _ => rho H T 0) (𝓝[<] T) (Metric.ball 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  obtain ⟨r,hr,hu⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (T,0))) δ hδ
  have hl := (ell_zero T).mul_const R
  rw [zero_mul] at hl
  filter_upwards [self_mem_nhdsWithin,(tendsto_nhdsWithin_of_tendsto_nhds
    (s := Iio T) tendsto_id).eventually (Metric.ball_mem_nhds T hr),
    hl.eventually (gt_mem_nhds hr)] with t ht ht' he x hx
  rw [dist_comm]
  refine hu (x := (t,ell T t • x)) ?_
  rw [Prod.dist_eq,dist_zero_right,norm_smul_of_nonneg (ell_pos ht).le]
  rw [Metric.mem_ball,dist_zero_right] at hx
  exact max_lt ht' ((mul_lt_mul_of_pos_left hx (ell_pos ht)).trans he)

/-- The recentered values also converge in the local $L^3$ norm. -/
theorem recentered_values {H : Gas} (hc : Continuous (Function.uncurry (rho H)))
    (T R : ℝ) :
    (∀ t, MemLp (fun x => rho H t (ell T t • x) - rho H T 0) 3 (inside R)) ∧
    Tendsto (fun t => (eLpNorm (fun x => rho H t (ell T t • x) - rho H T 0)
      3 (inside R)).toReal) (𝓝[<] T) (𝓝 0) := by
  let f (t : ℝ) (x : Vel) := rho H t (ell T t • x) - rho H T 0
  have hf (t : ℝ) : Continuous (f t) := (hc.comp
    (show Continuous (fun x : Vel => (t,ell T t • x)) by fun_prop)).sub continuous_const
  have hm : IsFiniteMeasure (inside R) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hae : ∀ᵐ x ∂inside R, x ∈ Metric.ball (0:Vel) R := ae_restrict_mem measurableSet_ball
  refine ⟨fun t => ?_,?_⟩
  · obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Vel) R).exists_bound_of_continuousOn
      (hf t).continuousOn
    exact MemLp.of_bound (hf t).aestronglyMeasurable K
      (hae.mono fun x hx => hK x (Metric.ball_subset_closedBall hx))
  have h₁ : MemLp (fun _ : Vel => (1:ℝ)) 3 (inside R) := memLp_const _
  let K := (eLpNorm (fun _ : Vel => (1:ℝ)) 3 (inside R)).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let a := δ / (K + 1)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (recentered_uniform hc T R) a ha] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  have hb : ∀ᵐ x ∂inside R, ‖f t x‖ ≤ (a • (fun _ : Vel => (1:ℝ))) x := by
    filter_upwards [hae] with x hx
    simpa only [f,dist_comm (rho H T 0),dist_eq_norm,Pi.smul_apply,smul_eq_mul,mul_one]
      using (ht x hx).le
  refine (ENNReal.toReal_mono (h₁.const_smul a).eLpNorm_ne_top
    (eLpNorm_mono_ae_real (hf t).aestronglyMeasurable hb)).trans_lt ?_
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg ha.le]
  change a * K < δ
  calc
    _ < a * (K+1) := mul_lt_mul_of_pos_left (lt_add_one _) ha
    _ = δ := div_mul_cancel₀ _ (by positivity)

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
