module

public import Landau.Hydro.Away
public import Landau.Construction.Equation
public import Landau.Data.Trace

/-!
# Raw moments away from the focus

The final paragraph of §4.2 bounds velocity moments through order two
on [0,T] and passes to the trace locally uniformly off the origin.
Here we also obtain continuity of the limiting moments there. This
allows the position to vary while t tends to one and makes it possible
to divide by the limiting density when computing the other fields.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace Landau

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)

include hg

/-- Uniform bound on all absolute moments through order two before focusing. -/
theorem slab_moments {T : ℝ} (hT : T < 1) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vel) :
    Integrable (fun v => (1 + ‖v‖ ^ 2) * |physical ε g t x v|) ∧
    (∫ v, (1 + ‖v‖ ^ 2) * |physical ε g t x v|) ≤
      Hydro.amplitude ε (3 * C 0) * ((1 - T) ^ 3)⁻¹ * ∫ y, Phi y :=
  Hydro.slab_bound hg.pos hg.profile (fun _ ht => hg.measurable_velocity ht) hT ht x

/-- Each pre-focusing slice has finite moments. -/
theorem physical_moments {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : Vel) :
    FiniteVelocityMoments (physical ε g t x) :=
  Hydro.finite_moments hg.pos hg.profile ht (hg.measurable_velocity ht x)

/-- The limiting moments exist at positive distance from the focus. -/
theorem exterior_moments {x : Vel} (hx : x ≠ 0) :
    FiniteVelocityMoments (fun v => focusTrace ε g (x, v)) :=
  Hydro.trace_moments hg.pos hg.profile hg.trace hx

/-- The limiting density off the focus is strictly positive. -/
theorem exterior_rho_pos {x : Vel} (hx : x ≠ 0) :
    0 < rho (fun v => focusTrace ε g (x, v)) :=
  integral_pos_of_integrable_nonneg_ne_zero
    (hg.focusTrace_c1.continuous.comp (continuous_const.prodMk continuous_id))
    (hg.exterior_moments hx).mass (fun v => (hg.focusTrace_pos (x, v)).le)
    (hg.focusTrace_pos (x, 0)).ne'

/-- The limiting temperature is strictly positive as well. -/
theorem exterior_theta_pos {x : Vel} (hx : x ≠ 0) :
    0 < theta (fun v => focusTrace ε g (x, v)) := by
  let b := bulk (fun v => focusTrace ε g (x, v))
  refine mul_pos (inv_pos.mpr (mul_pos (by norm_num) (hg.exterior_rho_pos hx)))
    (integral_pos_of_integrable_nonneg_ne_zero (x := basisVec 0 + b) ?_
      ((hg.exterior_moments hx).centered b) ?_ ?_)
  · exact ((continuous_id.sub continuous_const).norm.pow 2).mul
      (hg.focusTrace_c1.continuous.comp (continuous_const.prodMk continuous_id))
  · exact fun v => mul_nonneg (sq_nonneg _) (hg.focusTrace_pos _).le
  · rw [add_sub_cancel_right, norm_basisVec, one_pow, one_mul]
    exact (hg.focusTrace_pos _).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Vel → E}

/-- Velocity tests of at most quadratic growth converge uniformly outside
every ball of fixed positive radius. -/
theorem exterior_test {d : ℝ} (hd : 0 < d)
    (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) :
    TendstoUniformlyOn (fun t x => ∫ v, physical ε g t x v • W v)
      (fun x => ∫ v, focusTrace ε g (x, v) • W v) (𝓝[<] 1) {x | d ≤ ‖x‖} := by
  simpa only [show 2 * (d / 2) = d by ring] using
    Hydro.tendsto_moment_away hg.pos hg.profile hg.trace
      (fun _ ht => hg.measurable_velocity ht) (half_pos hd) hW hW'

/-- The same statement in local uniform form on the punctured space. -/
theorem exterior_test_local (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) :
    TendstoLocallyUniformlyOn (fun t x => ∫ v, physical ε g t x v • W v)
      (fun x => ∫ v, focusTrace ε g (x, v) • W v) (𝓝[<] 1) {x | x ≠ 0} :=
  Hydro.tendsto_moment_locallyUniformly hg.pos hg.profile hg.trace
    (fun _ ht => hg.measurable_velocity ht) hW hW'

/-- An integrable majorant on a neighbourhood gives continuity of a trace moment. -/
theorem exterior_test_continuousAt {x : Vel} (hx : x ≠ 0)
    (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) :
    ContinuousAt (fun y => ∫ v, focusTrace ε g (y, v) • W v) x := by
  have hp := norm_pos_iff.mpr hx
  have hd : 0 < ‖x‖ / 4 := by positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun y v => focusTrace ε g (y, v) • W v)
    (Hydro.farBound ε (3 * C 0) (‖x‖ / 4))
    (.of_forall fun y => ?_) ?_ (Hydro.integrable_farBound _ _ _) (.of_forall fun v => ?_)
  · exact (hg.focusTrace_c1.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.smul hW.aestronglyMeasurable
  · filter_upwards [(continuous_norm.tendsto x).eventually_const_lt
      (by linarith : 2 * (‖x‖ / 4) < ‖x‖)] with y hy
    refine .of_forall fun v => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hW' v) (abs_nonneg _)).trans
      (Hydro.trace_weighted_away hg.pos hg.profile hg.trace hd hy.le v)
  · exact ((hg.focusTrace_c1.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto x).smul tendsto_const_nhds

/-- The raw velocity moments have a joint space-time limit at each exterior point. -/
theorem exterior_test_joint {x : Vel} (hx : x ≠ 0)
    (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) :
    Tendsto (fun p : ℝ × Vel => ∫ v, physical ε g p.1 p.2 v • W v)
      (𝓝[<] 1 ×ˢ 𝓝 x) (𝓝 (∫ v, focusTrace ε g (x, v) • W v)) := by
  have hp := norm_pos_iff.mpr hx
  have hu := hg.exterior_test (half_pos hp) hW hW'
  have hc := hg.exterior_test_continuousAt hx hW hW'
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hy := (continuous_norm.tendsto x).eventually_const_lt (half_lt_self hp)
  have hl := Metric.tendsto_nhds.mp hc.tendsto _ (half_pos hδ)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hδ)).prod_mk
    (hy.and hl)] with p hp
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ((dist_comm _ _).trans_lt
    (hp.1 p.2 hp.2.1.le)) hp.2.2).trans_eq (add_halves δ))

end Controlled

end Landau
