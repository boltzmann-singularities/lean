module

public import BoltzmannBlowup.Fluid.Advection.Kernel

/-!
# Spatial calculus for the heat equation with source

The operator `response` in §2 (`sec:regular`) integrates the heat
propagator against a source from time zero. `response_word` passes
all spatial derivatives to the source and `response_continuous`
proves joint continuity on the closed slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

open Energy (SquareBound)

/-- The contribution of a source to the solution, with zero initial value. -/
def response (f : Scalar) : Scalar := fun t x =>
  ∫ s in Icc 0 t, heat (t - s) (f s) x

variable {S t : ℝ} {f : Scalar}

/-- The source contribution vanishes at time zero. -/
theorem response_zero (f : Scalar) : response f 0 = 0 := by
  funext x
  simp [response]

/-- The time integrand is jointly continuous. The heat scale is extended
continuously to zero when the elapsed time is negative. -/
theorem kernel_continuous (hf : Bounded S f) :
    ContinuousOn (fun z : (ℝ × Vel) × ℝ => heat (z.1.1 - z.2) (f z.2) z.1.2)
      ((Icc 0 S ×ˢ univ) ×ˢ Icc 0 S) :=
  heat_continuous hf (by fun_prop) (by fun_prop) (by fun_prop) (fun _ hz => hz.2)

/-- Absolute integrability on a time interval with moving endpoint. -/
theorem kernel_integrable (hf : Bounded S f) (ht : t ∈ Icc 0 S) (x : Vel) :
    IntegrableOn (fun s => heat (t - s) (f s) x) (Icc 0 t) :=
  ((kernel_continuous hf).comp (f := fun s => ((t,x),s))
    (s := Icc 0 t) (by fun_prop)
    (fun s hs => ⟨⟨ht,trivial⟩,Icc_subset_Icc le_rfl ht.2 hs⟩)).integrableOn_Icc

/-- Uniform bounds imply joint continuity of the heat response. -/
theorem response_continuous (hf : Bounded S f) :
    ContinuousOn (Function.uncurry (response f)) (Icc 0 S ×ˢ univ) := by
  obtain ⟨B,_,hb⟩ := (hf.bound []).sup
  exact continuousOn_timeIntegral
    (t := fun z : ℝ × Vel => z.1) (f := fun z s => heat (z.1 - s) (f s) z.2)
    continuous_fst.continuousOn (fun _ hz => hz.1) (kernel_continuous hf)
    (fun _ _ _ hs => heat_bound (hb () _ hs) _ _)

/-- Domination of the time integral and of every derivative. -/
theorem response_control (hf : Bounded S f) (ht : t ∈ Icc 0 S) :
    Controlled (volume.restrict (Icc 0 t)) (fun s => heat (t - s) (f s)) := by
  refine ⟨?_,fun x => (kernel_integrable hf ht x).aestronglyMeasurable,fun l => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (heat_slice (bounded_slice hf (Icc_subset_Icc le_rfl ht.2 hs)) _).smooth
  · obtain ⟨B,_,hb⟩ := (hf.bound l).sup
    refine ⟨fun _ => B,integrableOn_const measure_Icc_lt_top.ne,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs' : s ∈ Icc 0 S := Icc_subset_Icc le_rfl ht.2 hs
    rw [heat_word (bounded_slice hf hs')]
    exact heat_bound (hb () _ hs') _

/-- The spatial derivatives of the heat response are responses to the
corresponding derivatives of the source. -/
theorem response_word (hf : Bounded S f) (ht : t ∈ Icc 0 S) (l : List Idx) :
    xDeriv l (response f t) = response (jet l f) t := by
  funext x
  unfold response
  rw [(response_control hf ht).formula]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  rw [heat_word (bounded_slice hf (Icc_subset_Icc le_rfl ht.2 hs))]
  rfl

/-- A uniform bound for the source gives a uniform bound for its heat integral. -/
theorem response_bound {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 S, ∀ x, |f s x| ≤ B)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    |response f t x| ≤ S * B := by
  rw [← Real.norm_eq_abs,response]
  refine (norm_integral_le_of_norm_le (integrableOn_const
    (C := B) (s := Icc 0 t) (μ := volume) measure_Icc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact heat_bound (hb _ (Icc_subset_Icc le_rfl ht.2 hs)) _ _
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ht.1,sub_zero]
    exact mul_le_mul_of_nonneg_right ht.2 hB

/-- The response is a smooth multiplier if its source is one. -/
theorem response_bounded (hS : 0 < S) (hf : Bounded S f) : Bounded S (response f) where
  smooth _ _ ht := (response_control hf ht).contDiff
  bound l := by
    have hh : Bounded S (jet l f) := hf.jet l
    obtain ⟨B,hB,hb⟩ := (hf.bound l).sup
    refine ⟨fun _ => (response_continuous hh).congr ?_,
      S * B,by positivity,fun _ t ht x => ?_⟩
    · intro z hz
      exact congrFun (response_word hf hz.1 l) z.2
    · change |xDeriv l (response f t) x| ≤ _
      rw [response_word hf ht]
      exact response_bound hB (hb ()) ht x

end BoltzmannBlowup.Fluid.Thermal.Advection
