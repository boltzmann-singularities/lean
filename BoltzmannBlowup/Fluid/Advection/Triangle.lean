module

public import BoltzmannBlowup.Fluid.Advection.Regular
public import BoltzmannBlowup.Fluid.Advection.Free

/-!
# Interchanging the two time integrals

In the temperature problem of §2 (`sec:regular`), `triangle`
interchanges two integrals over the region from source time to
observation time. `response_integrated` then gives the equation
satisfied by the inhomogeneous term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {S t : ℝ} {f : Scalar}

/-- Interchange two time integrals over a triangle. -/
theorem triangle {g : ℝ × ℝ → ℝ} (h : ContinuousOn g (Icc 0 t ×ˢ Icc 0 t)) :
    (∫ s in Icc 0 t, ∫ r in Icc s t, g (s,r)) =
      ∫ r in Icc 0 t, ∫ s in Icc 0 r, g (s,r) := by
  let μ := volume.restrict (Icc 0 t)
  let E := {z : ℝ × ℝ | z.1 ≤ z.2}
  have hm : MeasurableSet E := measurableSet_le measurable_fst measurable_snd
  have hi : Integrable g (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc
    _ = ∫ s, ∫ r, E.indicator g (s,r) ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have he : (fun r => E.indicator g (s,r)) = (Ici s).indicator (fun r => g (s,r)) := by
        ext r
        simp only [E,indicator,mem_Ici,mem_ofPred_eq]
      have ht' : Ici s ∩ Icc 0 t = Icc s t := by
        ext r
        simp only [mem_inter_iff,mem_Ici,mem_Icc]
        exact ⟨fun h' => ⟨h'.1,h'.2.2⟩,fun h' => ⟨h'.1,hs.1.trans h'.1,h'.2⟩⟩
      rw [he,integral_indicator measurableSet_Ici]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ici,ht']
    _ = ∫ r, ∫ s, E.indicator g (s,r) ∂μ ∂μ := by
      rw [← integral_prod _ (hi.indicator hm),← integral_prod_symm _ (hi.indicator hm)]
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have he : (fun s => E.indicator g (s,r)) = (Iic r).indicator (fun s => g (s,r)) := by
        ext s
        simp only [E,indicator,mem_Iic,mem_ofPred_eq]
      have ht' : Iic r ∩ Icc 0 t = Icc 0 r := by
        ext s
        simp only [mem_inter_iff,mem_Iic,mem_Icc]
        exact ⟨fun h' => ⟨h'.2.1,h'.1⟩,fun h' => ⟨h'.2,h'.1,h'.2.trans hr.2⟩⟩
      rw [he,integral_indicator measurableSet_Iic]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Iic,ht']

/-- Spatial Laplacian at each time. -/
def diffusion (f : Scalar) : Scalar := fun t => lap (f t)

/-- Uniform spatial estimates persist under the spatial Laplacian. -/
theorem regular_diffusion (hf : HydroRegular S f) : HydroRegular S (diffusion f) := by
  have he : diffusion f = ∑ i : Idx, jet [i,i] f := by
    funext s
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact regular_sum fun _ => regular_word hf _

/-- Commutation of the spatial Laplacian and the temperature response. -/
theorem response_lap (hf : HydroRegular S f) (ht : t ∈ Icc 0 S) :
    lap (response f t) = response (diffusion f) t := by
  have hb := bounded_of_regular hf
  funext x
  have he (i : Idx) : D i (D i (response f t)) = response (jet [i,i] f) t :=
    response_word hb ht [i,i]
  simp only [Pressure.lap,Finset.sum_apply,he,response]
  rw [← integral_finsetSum _ (fun i _ => kernel_integrable
    (bounded_of_regular (regular_word hf [i,i])) ht x)]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  exact (mean_lap (regular_slice hf (Icc_subset_Icc le_rfl ht.2 hs)) x (spread (t - s))).symm

private theorem heat_from_source {g : Vel → ℝ} {s : ℝ} (hg : Slice g) (hst : s ≤ t) (x : Vel) :
    heat (t - s) g x - g x = ∫ r in Icc s t, 3 * heat (r - s) (lap g) x := by
  rw [heat_integrated hg (sub_nonneg.mpr hst),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hst),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst]
  simpa only [sub_self] using (intervalIntegral.integral_comp_sub_right (a := s) (b := t)
    (fun r => 3 * heat r (lap g) x) s).symm

/-- The integrated heat equation for the inhomogeneous contribution. -/
theorem response_integrated (hf : HydroRegular S f) (ht : t ∈ Icc 0 S) (x : Vel) :
    response f t x - (∫ s in Icc 0 t, f s x) =
      ∫ r in Icc 0 t, 3 * lap (response f r) x := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => 3 * heat (z.2 - z.1) (lap (f z.1)) x)
      (Icc 0 t ×ˢ Icc 0 t) := by
    refine continuousOn_const.mul ?_
    exact heat_continuous (bounded_of_regular (regular_diffusion hf))
      (r := fun z : ℝ × ℝ => z.2 - z.1) (s := Prod.fst) (x := fun _ => x)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ hz => Icc_subset_Icc le_rfl ht.2 hz.1)
  have hi : IntegrableOn (fun s => f s x) (Icc 0 t) :=
    ((hf.time_cont [] x).mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc
  refine Eq.trans ?_ ((triangle hc).trans ?_)
  · rw [response,← integral_sub (kernel_integrable (bounded_of_regular hf) ht x) hi]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    exact heat_from_source (regular_slice hf (Icc_subset_Icc le_rfl ht.2 hs)) hs.2 x
  · refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [response_lap hf (Icc_subset_Icc le_rfl ht.2 hr),integral_const_mul]
    rfl

end BoltzmannBlowup.Fluid.Thermal.Advection
