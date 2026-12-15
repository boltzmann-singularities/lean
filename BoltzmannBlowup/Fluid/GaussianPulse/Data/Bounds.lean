module

public import BoltzmannBlowup.Conservation.Transport
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Limits

/-!
# All-time bounds for the incoming Gaussian pulse

The data in `eq:data` are stationary along free transport. Use the
full phase bound at the initial time and invariance of the phase
measure to recover the spatial estimates at every real time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

variable {H : Gas} {b : Bool}

private theorem dx_shift (hs : ContDiff ℝ ∞ (Function.uncurry (H 0)))
    (he : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v)
    (i : Fin 3) (t : ℝ) (x v : Vel) :
    dx H i t x v =
      fderiv ℝ (Function.uncurry (H 0)) (freeX ε (-t) x v,v) (axis i,0) := by
  have hf : (fun y => H t y v) =
      Function.uncurry (H 0) ∘ (fun y => (y + ((-t)/ε) • v, v)) := funext fun _ => he ..
  have h := ((hs.differentiable (by simp)) (freeX ε (-t) x v,v)).hasFDerivAt.comp x
    (((hasFDerivAt_id (𝕜 := ℝ) x).add_const (((-t)/ε) • v)).prodMk (hasFDerivAt_const v x))
  simp only [id_eq] at h
  rw [dx,hf,h.fderiv]
  rfl

private theorem dx_le (hs : ContDiff ℝ ∞ (Function.uncurry (H 0)))
    (he : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v)
    (i : Fin 3) (t : ℝ) (x v : Vel) :
    |dx H i t x v| ≤ PhasePulse.gradient H 0 (freeX ε (-t) x v) v := by
  let L := fderiv ℝ (Function.uncurry (H 0)) (freeX ε (-t) x v,v)
  rw [dx_shift hs he]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun j => L (axis j,0) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem dx_moment (hs : ContDiff ℝ ∞ (Function.uncurry (H 0)))
    (he : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v)
    (hg : Integrable (phaseWeight (7/4) (PhasePulse.gradient H 0)) (volume.prod volume) ∧
      phaseNorm (7/4) (PhasePulse.gradient H 0) ≤ δ) (i : Fin 3) (t : ℝ) :
    Integrable (phaseWeight (7/4) (dx H i t)) (volume.prod volume) ∧
      phaseNorm (7/4) (dx H i t) ≤ δ := by
  have hm : Continuous (Function.uncurry (dx H i t)) := by
    have h := (hs.continuous_fderiv_apply (by simp)).comp
      (show Continuous (fun z : Phase =>
        ((freeX ε (-t) z.1 z.2,z.2),(axis i,(0:Vel)))) by unfold freeX;fun_prop)
    exact h.congr (fun p => (dx_shift hs he i t p.1 p.2).symm)
  have h := IntegralBound.of_nonneg (phase_nonneg _ _) hg.1 hg.2
  have hi := h.comp (measurePreserving_flight_shear ((-t)/ε))
    (phase_continuous (PhasePulse.gradient_continuous hs) _).measurable
  have hu : IntegralBound (volume.prod volume) (phaseWeight (7/4) (dx H i t)) δ := by
    refine hi.mono fun p => ?_
    rw [abs_of_nonneg (phase_nonneg ..)]
    exact mul_le_mul_of_nonneg_left
      ((dx_le hs he i t p.1 p.2).trans (le_abs_self _)) (Real.rpow_nonneg (bracket_pos _).le _)
  exact ⟨hu.integrable (phase_continuous hm _).measurable,(le_abs_self _).trans hu.abs_le⟩

/-- The full phase estimates imply the bounds consumed by the mild
solution construction. Spatial derivatives alone are transported
without change, so their estimates hold at every real time. -/
theorem Estimate.bounds (h : Estimate ε T δ η b H) (hT : 0 ≤ T) (hη : 1/512 ≤ η)
    (hδ : 0 < δ) (he : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v)
    (hn : ∀ t x v, 0 ≤ H t x v) : Pulse.Bounds ε T δ b H := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  refine ⟨he,h.smooth,hn,fun _ _ _ => (le_abs_self _).trans (h.value ..),?_,?_,
    fun t => ⟨h.second t,(h.value_half t).trans (half_le_self hδ.le)⟩,
    dx_moment (h.smooth 0) he (h.moment 0 hz)⟩
  · intro hb t x v
    refine ((le_abs_self _).trans (h.improved hb t x v)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (decay_mono (add_le_add_right hη (3:ℝ)) v)
      (Real.rpow_nonneg (bracket_pos _).le _)) hδ.le
  · intro i t x v
    refine (dx_le (h.smooth 0) he i t x v).trans ?_
    have hu := h.pointwise 0 hz (freeX ε (-t) x v) v
    exact hu.trans_eq (congrArg (δ * ·)
      (show narrow ε T decayQ 0 (freeX ε (-t) x v) v = narrow ε T decayQ t x v by
        simpa only [zero_sub] using narrow_flight ε T decayQ t 0 x v))

end Data

/-- Finite sums are freely transported for all times. -/
theorem segment_free (ε T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) (t : ℝ) (x v : Vel) :
    segment ε T S d N J t x v = segment ε T S d N J 0 (freeX ε (-t) x v) v := by
  rw [Data.segment_apply,Data.segment_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [shell,shell,Data.chart_free ε T (N+k) t x v]

/-- Simultaneous positivity of the full Gaussian pulse and all segments. -/
theorem eventually_nonnegative (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∀ᶠ N in atTop, (∀ t x v, 0 ≤ series ε T S d N t x v) ∧
      ∀ J t x v, 0 ≤ segment ε T S d N J t x v := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lower hS hd)
  filter_upwards [eventually_ge_atTop k] with N hN
  have h (j : ℕ) (t : ℝ) (x v : Vel) : 0 ≤ shell ε T S d (N+j) t x v :=
    mul_nonneg (pow_nonneg (div_pos (radius_pos _) hε).le _)
      ((div_nonneg (positivePart_nonneg ..) zero_le_two).trans (hk (N+j) (by omega) _))
  refine ⟨fun t x v => tsum_nonneg (fun j => h j t x v),fun J t x v => ?_⟩
  rw [Data.segment_apply]
  exact Finset.sum_nonneg fun j _ => h j t x v

end BoltzmannBlowup.Fluid.GaussianPulse
