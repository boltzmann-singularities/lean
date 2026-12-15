module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Sharp

/-!
# Attainment and measurability of the spatial supremum

The observation after `eq:data` takes the supremum in x before the
velocity integral. For each velocity the Gaussian gives decay in x,
so this supremum is a maximum. Its extended nonnegative weighted
version is lower semicontinuous in v.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {S : Packets} {N : ℕ} {ε d : ℝ}

/-- Velocity weight times the spatial supremum used in the extended integral. -/
def peakValue (m : ℝ) (f : Vel → Vel → ℝ) (v : Vel) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal (bracket v ^ m * |f x v|)

/-- The weighted supremum of continuous slices is lower semicontinuous,
even with an uncountable set of positions. -/
theorem peakValue_lowerSemicontinuous {f : Vel → Vel → ℝ}
    (hf : Continuous (Function.uncurry f)) (m : ℝ) : LowerSemicontinuous (peakValue m f) := by
  have hb : Continuous (fun v : Vel => bracket v ^ m) :=
    (show Continuous bracket by unfold bracket;fun_prop).rpow_const
      (fun v => Or.inl (bracket_pos v).ne')
  refine lowerSemicontinuous_iSup fun x => ?_
  have hc : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  exact (ENNReal.continuous_ofReal.comp (hb.mul hc.abs)).lowerSemicontinuous

/-- The Gaussian envelope vanishes at spatial infinity for every fixed velocity. -/
theorem Controls.spatial_decay (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (T t : ℝ) (v : Vel) :
    Tendsto (fun x => series ε T S d N t x v) (cocompact Vel) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  have ht : Tendsto (fun x => ‖Y ε T t x v‖) (cobounded Vel) atTop := by
    apply tendsto_atTop.mpr
    intro b
    let c := ((T-t)/ε) • v
    filter_upwards [eventually_cobounded_le_norm (b + ‖c‖)] with x hx
    have h := norm_sub_le (x+c) c
    rw [add_sub_cancel_right] at h
    exact le_of_add_le_add_right (hx.trans h)
  have hg := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht)
  have hu := hg.const_mul (6 * ((1+4*ε)^order d * (ε^3)⁻¹))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun x => hN.series_nonneg hε _ _ _ _) (fun x => ?_)
  exact (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_rpow (one_le_bracket v) hd.le)).trans (hN.weighted_series hε hd T t x v))

private theorem maximum_aux {f : Vel → Vel → ℝ} {v : Vel}
    (h : Continuous (Function.uncurry f)) (hn : ∀ x w, 0 ≤ f x w)
    (ht : Tendsto (fun x => f x v) (cocompact Vel) (𝓝 0)) :
    ∃ x, (∀ y, f y v ≤ f x v) ∧
      ∀ m, peakValue m f v = ENNReal.ofReal (bracket v ^ m * f x v) := by
  have hc : Continuous (fun x => f x v) :=
    h.comp (show Continuous (fun x : Vel => (x,v)) by fun_prop)
  have hmax : ∃ x, ∀ y, f y v ≤ f x v := by
    by_cases hp : ∃ a, 0 < f a v
    · obtain ⟨a,ha⟩ := hp
      exact hc.exists_forall_ge' a ((ht.eventually (gt_mem_nhds ha)).mono fun _ h => h.le)
    exact ⟨0,fun y => (le_of_not_gt fun h => hp ⟨y,h⟩).trans (hn 0 v)⟩
  obtain ⟨x,hx⟩ := hmax
  refine ⟨x,hx,fun m => le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le x ?_)⟩
  · rw [abs_of_nonneg (hn y v)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hx y) (Real.rpow_nonneg (bracket_pos v).le _))
  · rw [abs_of_nonneg (hn x v)]

/-- At any velocity the supremum is attained at some finite position,
with the same maximizer for every velocity weight. -/
theorem Controls.maximum (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (T t : ℝ) (v : Vel) :
    ∃ x, (∀ y, series ε T S d N t y v ≤ series ε T S d N t x v) ∧
      ∀ m, peakValue m (series ε T S d N t) v =
        ENNReal.ofReal (bracket v ^ m * series ε T S d N t x v) := by
  exact maximum_aux (hN.valid.series_smooth hε T d t).continuous (hN.series_nonneg hε T t)
    (hN.spatial_decay hε hd T t v)

/-- The real maximum in x is a measurable function of v. -/
theorem Controls.measurable_max (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (T t : ℝ) : Measurable (fun v => ⨆ x, series ε T S d N t x v) := by
  have hm := (peakValue_lowerSemicontinuous (hN.valid.series_smooth hε T d t).continuous
    0).measurable
  have he : (fun v => ⨆ x, series ε T S d N t x v) =
      fun v => (peakValue 0 (series ε T S d N t) v).toReal := by
    funext v
    obtain ⟨x,hx,h⟩ := hN.maximum hε hd T t v
    rw [h,Real.rpow_zero,one_mul,ENNReal.toReal_ofReal (hN.series_nonneg hε _ _ _ _)]
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt hx (fun _ hs => ⟨x,hs⟩)
  rw [he]
  exact hm.ennreal_toReal

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
