module

public import BoltzmannBlowup.Fluid.Hydro.Scale
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Square-integrable envelopes for fluid trajectories

For the strong regularity in `eq:NS` we record uniform control from
the fundamental theorem of calculus applied to a squared derivative.
This gives a common integrable majorant for time limits on a closed
interval. We use no global spatial decay assumption.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Regular

variable {S : ℝ} {f : ℝ → Vel → ℝ}

/-- Continuity of a spatial derivative with position fixed. -/
theorem HydroRegular.time_cont (h : HydroRegular S f) (l : List (Fin 3)) (x : Vel) :
    ContinuousOn (fun t => xDeriv l (f t) x) (Icc 0 S) :=
  (h.continuous l).comp (f := fun t => (t,x)) (by fun_prop) (fun _ ht => ⟨ht,trivial⟩)

/-- Space-time square integrability of any component and its jets. -/
theorem HydroRegular.integrable_sq (h : HydroRegular S f) (l : List (Fin 3)) :
    Integrable (fun z : ℝ × Vel => (xDeriv l (f z.1) z.2)^2)
      ((volume.restrict (Icc 0 S)).prod volume) := by
  obtain ⟨C, _, hC⟩ := h.bounds l
  have hm : AEStronglyMeasurable (fun z : ℝ × Vel => (xDeriv l (f z.1) z.2)^2)
      ((volume.restrict (Icc 0 S)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((h.continuous l).pow 2).aestronglyMeasurable (measurableSet_Icc.prod .univ)
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hC t ht).2.1
  · refine (integrable_const C).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Real.norm_eq_abs, abs_sq]
    rw [abs_of_nonneg (integral_nonneg fun x => sq_nonneg (xDeriv l (f t) x))]
    exact (hC t ht).2.2

/-- A pointwise bound with one common L² function for the entire time interval. -/
theorem HydroComponent.envelope (h : HydroComponent S f) (hS : 0 ≤ S) (l : List (Fin 3)) :
    ∃ g : Vel → ℝ, MemLp g 2 volume ∧ ∀ t ∈ Icc 0 S, ∀ x, |xDeriv l (f t) x| ≤ g x := by
  let v := fun t x => xDeriv l (f t) x
  let d := fun t x => xDeriv l (hydroTime S f t) x
  let B := fun x t => (v t x)^2 + (d t x)^2
  let A := fun x => (v 0 x)^2 + ∫ t in Icc 0 S, B x t
  have hB (x t) : 0 ≤ B x t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA (x) : 0 ≤ A x := add_nonneg (sq_nonneg _) (integral_nonneg (hB x))
  obtain ⟨_, _, hC⟩ := h.bounds l
  have hAi : Integrable A :=
    (hC 0 (left_mem_Icc.mpr hS)).2.1.add
      ((h.integrable_sq l).add (h.time.integrable_sq l)).integral_prod_right
  refine ⟨fun x => Real.sqrt (A x), ?_, fun t ht x => ?_⟩
  · refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hAi.aestronglyMeasurable)).mpr ?_
    simp only [Real.sq_sqrt (hA _)]
    exact hAi
  have hv : ContinuousOn (fun s => v s x) (Icc 0 S) := h.time_cont _ _
  have hd : ContinuousOn (fun s => d s x) (Icc 0 S) := h.time.time_cont _ _
  have hi : IntegrableOn (B x) (Icc 0 S) :=
    ((hv.pow 2).add (hd.pow 2)).integrableOn_Icc
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hD : ContinuousOn (fun s => 2 * v s x * d s x) (Icc 0 t) :=
    (continuousOn_const.mul (hv.mono hsub)).mul (hd.mono hsub)
  have hFTC : (∫ s in (0:ℝ)..t, 2 * v s x * d s x) = (v t x)^2 - (v 0 x)^2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun s => (v s x)^2)
      ht.1 ((hv.mono hsub).pow 2) ?_ (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact hD))
    intro s hs
    have hm := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
    have H := (h.deriv l s (mem_of_mem_nhds hm) x).hasDerivAt hm
    simpa [v, d, Pi.pow_def] using (H.pow 2).hasDerivWithinAt (s := Ioi s)
  have hsub' : Ioc 0 t ⊆ Icc 0 S := Ioc_subset_Icc_self.trans hsub
  rw [intervalIntegral.integral_of_le ht.1] at hFTC
  refine (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  change (v t x)^2 ≤ (v 0 x)^2 + _
  rw [← sub_le_iff_le_add', ← hFTC]
  refine (integral_mono (hD.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hi.mono_set hsub') (fun s => ?_)).trans
    (integral_mono_measure (Measure.restrict_mono hsub' le_rfl) (.of_forall (hB x)) hi)
  dsimp [B]
  nlinarith [sq_nonneg (v s x - d s x)]

end BoltzmannBlowup.Fluid
