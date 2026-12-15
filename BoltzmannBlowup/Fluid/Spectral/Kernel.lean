module

public import BoltzmannBlowup.Fluid.Spectral.Basic
public import BoltzmannBlowup.Fluid.Gain.Radial
public import BoltzmannBlowup.Collision.Radial

/-!
# A square-integrable majorant for the cutoff gain kernel

For the compactness argument of Remark 4 after `sec:conclude`, truncate
the incoming velocity and the relative speed. The radial change of
variables for the outgoing partner gives the majorant
`2 B D / ‖z - v‖` on the remaining velocities. This singularity
is locally square integrable in dimension three.
The main declarations are `majorant_l2` and `majorant_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Spectral

open Gain (innerPower measurable_inner_power inner_power_bound inner_power_nonneg)

variable {B A D : ℝ}

private theorem inner_l2 (hD : 0 < D) : MemLp (innerPower 1 D) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_inner_power 1 D).aestronglyMeasurable).mpr ?_
  have he (w : Vel) : innerPower 1 D w ^ 2 = innerPower 2 D w := by
    unfold innerPower
    split
    · rw [Real.rpow_neg_one,inv_pow,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    · norm_num
  simp_rw [he]
  exact (inner_power_bound (by norm_num : (2:ℝ) < 3) hD).integrable (measurable_inner_power 2 D)

/-- Kernel dominating a bounded weight on the collision cutoff. -/
def majorant (A D B : ℝ) (q : Vel × Vel) : ℝ :=
  (Metric.closedBall (0:Vel) A).indicator (fun _ => 2 * B * D) q.1 * innerPower 1 D (q.2 - q.1)

/-- Nonnegativity of the cutoff kernel. -/
theorem majorant_nonneg (A : ℝ) (hD : 0 < D) (hB : 0 ≤ B) (q : Vel × Vel) :
    0 ≤ majorant A D B q :=
  mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (inner_power_nonneg _ _ _)

/-- Square integrability of the cutoff kernel in the two velocities. -/
theorem majorant_l2 (A B : ℝ) (hD : 0 < D) :
    MemLp (majorant A D B) 2 (volume.prod volume) := by
  have hc := memLp_indicator_const (μ := (volume : Measure Vel)) 2
    (s := Metric.closedBall 0 A) measurableSet_closedBall.nullMeasurableSet (2 * B * D)
    (.inr measure_closedBall_lt_top.ne)
  exact (tensor_memLp hc (inner_l2 hD)).comp_measurePreserving
    (measurePreserving_prod_sub volume volume)

/-- Constant radial weight up to the speed cutoff. -/
private def radial (B D : ℝ) (_ : ℝ) : ℝ → ℝ≥0∞ :=
  (Iic D).indicator (fun _ => ENNReal.ofReal B)

private theorem radial_meas (B D : ℝ) : Measurable (Function.uncurry (radial B D)) :=
  (measurable_const.indicator measurableSet_Iic).comp measurable_snd

private theorem radial_le (hB : 0 ≤ B) (w : Vel) :
    ENNReal.ofReal (2 / ‖w‖) * (∫⁻ r in Ici ‖w‖, radial B D ‖w‖ r) ≤
      ENNReal.ofReal (2 * B * D * innerPower 1 D w) := by
  unfold radial innerPower
  rw [setLIntegral_indicator measurableSet_Iic, Iic_inter_Ici, setLIntegral_const,
    Real.volume_Icc]
  split
  · rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2 / ‖w‖ * (B * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sub_le_self _ (norm_nonneg w)) hB) (by positivity)
      _ = _ := by ring
  · rename_i hw
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hw)),mul_zero,mul_zero]
    exact zero_le

/-- The radial bound for a mixed pair consisting of one incoming and
one outgoing particle. No regularity in the velocity test is needed. -/
theorem majorant_bound (A D : ℝ) (hB : 0 ≤ B)
    {w : Vel × CollisionSpace → ℝ} (hw : Measurable w)
    (hb : ∀ p, w p ≤ if ‖p.1‖ ≤ A ∧ ‖p.1 - p.2.1‖ ≤ D then B else 0)
    (F : Vel × Vel → ℝ≥0∞) (hm : Measurable F) :
    (∫⁻ p, F (p.1, (Energy.afterPair p).2) * ENNReal.ofReal (w p) ∂Energy.collisionVolume) ≤
      ∫⁻ q, F q * ENNReal.ofReal (majorant A D B q) ∂volume.prod volume := by
  have hq : Measurable (majorant A D B) :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      ((measurable_inner_power _ _).comp (measurable_snd.sub measurable_fst))
  have hp : Measurable (fun p => (p.1, (Energy.afterPair p).2)) :=
    measurable_fst.prodMk (measurable_snd.comp Energy.after_preserving.measurable)
  rw [lintegral_prod (fun p : Vel × CollisionSpace => F (p.1, (Energy.afterPair p).2) *
      ENNReal.ofReal (w p)) ((hm.comp hp).mul hw.ennreal_ofReal).aemeasurable,
    lintegral_prod (fun q => F q * ENNReal.ofReal (majorant A D B q))
      (hm.mul hq.ennreal_ofReal).aemeasurable]
  refine lintegral_mono fun v => ?_
  have hf : Measurable (fun z => F (v,z)) := hm.comp (by fun_prop : Measurable (fun z => (v,z)))
  by_cases hv : ‖v‖ ≤ A
  · have hv' : v ∈ Metric.closedBall (0:Vel) A := by simpa using hv
    refine le_trans ?_ ((lintegral_postW_radial v hf (radial_meas B D)).trans_le ?_)
    · refine lintegral_mono fun p => mul_le_mul_right ?_ _
      refine (ENNReal.ofReal_le_ofReal (hb (v,p))).trans_eq ?_
      simp only [hv,true_and,radial,Set.indicator,mem_Iic]
      split <;> simp
    · refine lintegral_mono fun z => mul_le_mul_right ?_ _
      simp only [majorant,indicator_of_mem hv']
      exact radial_le hB _
  · refine le_trans (b := 0) (le_of_eq ?_) zero_le
    rw [← lintegral_zero (μ := collisionMeasure)]
    refine lintegral_congr fun p => ?_
    have hh : w (v,p) ≤ 0 := by simpa [hv] using hb (v,p)
    simp only [ENNReal.ofReal_of_nonpos hh,mul_zero]

end BoltzmannBlowup.Fluid.Spectral
