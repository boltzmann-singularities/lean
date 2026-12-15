module

public import BoltzmannBlowup.Fluid.UniformMoment.Continuous

/-!
# Integrated spatial supremum of the derivative density

The time weight controlling the absolute velocity integral in Section 5
is integrable. `density` supplies a common estimate on the integral of
the supremum in the paragraph after `eq:control`. It applies to every
gas with the same pointwise derivative majorant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T C D K : ℝ} {F G H : Gas}

/-- The absolute derivative density is nonnegative. -/
theorem derivativeMass_nonneg (F : Gas) (i : Fin 3) (t : ℝ) (x : Vel) :
    0 ≤ derivativeMass F i t x :=
  integral_nonneg fun _ => abs_nonneg _

/-- A quantitative density bound can be increased. -/
theorem Density.widen (h : Density T C F) (hCD : C ≤ D) : Density T D F where
  local_mass := h.local_mass
  bound i t ht x := ⟨(h.bound i t ht x).1, (h.bound i t ht x).2.trans
    (mul_le_mul_of_nonneg_right hCD (Gain.timeWeight_nonneg _ _))⟩
  measurable := h.measurable
  integrable := h.integrable
  total i := (h.total i).trans hCD

private theorem supremum_bound (h : Classical.Regularity ε T F)
    (hm : ∀ i t, t ∈ Ico 0 T → ∀ x,
      Gain.IntegralBound volume (Pulse.dx F i t x) (C * timeWeight T t)) (i : Fin 3) :
    Measurable (supremum T F i) ∧
    (∀ t ∈ Ico 0 T, ∀ x, derivativeMass F i t x ≤ supremum T F i t) ∧
    ∀ t, ‖supremum T F i t‖ ≤ (Ico 0 T).indicator (fun s => C * timeWeight T s) t := by
  have hb (t) (ht : t ∈ Ico 0 T) : BddAbove (range (derivativeMass F i t)) :=
    ⟨C * timeWeight T t, forall_mem_range.mpr fun x => (hm i t ht x).integral_abs_le⟩
  have hl (t) (ht : t ∈ Ico 0 T) (x) : derivativeMass F i t x ≤ supremum T F i t := by
    rw [supremum, indicator_of_mem ht]
    exact le_ciSup (hb t ht) x
  refine ⟨measurable_supremum h i hb, hl, fun t => ?_⟩
  by_cases ht : t ∈ Ico 0 T
  · have hn := (derivativeMass_nonneg F i t 0).trans (hl t ht 0)
    rw [Real.norm_of_nonneg hn, supremum, indicator_of_mem ht, indicator_of_mem ht]
    exact ciSup_le fun x => (hm i t ht x).integral_abs_le
  · rw [supremum, indicator_of_notMem ht, indicator_of_notMem ht, norm_zero]

/-- A local derivative mass estimate with an explicit time weight gives an
explicit bound on the time integral of the actual supremum. -/
theorem of_majorant (h : Classical.Regularity ε T F) (hC : 0 ≤ C)
    (hm : ∀ i t, t ∈ Ico 0 T → ∀ x,
      Gain.IntegralBound volume (Pulse.dx F i t x) (C * timeWeight T t)) :
    Density T (C + C * ∫ t in Ico 0 T, timeWeight T t) F := by
  have hu := supremum_bound h hm
  have hi : Integrable ((Ico 0 T).indicator (fun t => C * timeWeight T t)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (((Gain.integrableOn_timeWeight T 0 T).mono_set Ico_subset_Icc_self).const_mul C)
  have hs (i : Fin 3) : Integrable (supremum T F i) :=
    hi.mono' (hu i).1.aestronglyMeasurable (ae_of_all _ (hu i).2.2)
  refine ⟨fun i t ht x => ?_, fun i t ht x => ⟨(hu i).2.1 t ht x, ?_⟩,
    fun i => (hu i).1, hs, fun i => ?_⟩
  · exact (hm i t ht x).integrable
      (slice_meas (dx_continuous (h.phase _ ht) i).measurable x)
  · have he := (le_abs_self _).trans ((hu i).2.2 t)
    rw [indicator_of_mem ht] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hC (integral_nonneg (Gain.timeWeight_nonneg T))))
      (Gain.timeWeight_nonneg T t))
  · refine (integral_mono (hs i) hi fun t => (le_abs_self _).trans ((hu i).2.2 t)).trans ?_
    rw [integral_indicator measurableSet_Ico, integral_const_mul]
    exact le_add_of_nonneg_left hC

/-- The absolute spatial derivative has time-integrable density with
a common constant determined by its pointwise majorant. -/
theorem density (hε : 0 < ε) (hT : 0 ≤ T) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {G H F : Gas}, Classical.Regularity ε T F →
      UniformPerturb.Bounds ε T K G H F → Density T C F := by
  obtain ⟨A,hA,ha⟩ := Gain.mass_derivative hε hT
  have hn : 0 ≤ ∫ t in Ico 0 T, timeWeight T t := integral_nonneg (Gain.timeWeight_nonneg T)
  refine ⟨K * A + K * A * ∫ t in Ico 0 T, timeWeight T t, by positivity,
    fun {G H F} h hu => of_majorant h (mul_nonneg hK.le hA.le) (fun i t ht x => ?_)⟩
  rw [mul_assoc]
  exact (ha t ⟨ht.1, ht.2.le.trans (le_add_of_nonneg_right zero_le_one)⟩ ht.2.ne x).dom
    hK.le (hu.derivative i t ht x)

end BoltzmannBlowup.Fluid.UniformMoment
