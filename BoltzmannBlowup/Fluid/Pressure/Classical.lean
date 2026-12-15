module

public import BoltzmannBlowup.Fluid.Pressure.Basic

/-!
# Classical consequences of the regular slab formulation

For `eq:NS` as used in `sec:regular`, forgetting the pressure normalisation and restricting the
equation to the open time interval gives the ordinary classical
formulation. The endpoint continuity is the strong Sobolev continuity
from `HydroComponent.sobolev_continuous`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open Pressure

/-- The regular formulation gives the ordinary pointwise equations and
the strong Hᵐ condition for all m. -/
theorem StrongFlow.classicalFlow {ν T : ℝ} {u : Field}
    (h : StrongFlow ν T u) (hT : 0 < T) : ClassicalFlow ν T u := by
  obtain ⟨p, hp⟩ := h
  have slab {t : ℝ} (ht : t ∈ Ico 0 T) :
      ∃ S ∈ Ioo t T, NavierStokes ν S u p := by
    obtain ⟨S, hS, hS'⟩ := exists_between ht.2
    exact ⟨S, ⟨hS, hS'⟩, hp S ⟨ht.1.trans_lt hS, hS'⟩⟩
  refine ⟨fun S hS i => ((hp S hS).velocity i).sobolev,
    (hp (T/2) ⟨half_pos hT, half_lt_self hT⟩).compact, ?_, ?_, ?_, ⟨p, ?_⟩⟩
  · intro t ht
    obtain ⟨S, hS, hs⟩ := slab ht
    exact hs.div t ⟨ht.1, hS.1.le⟩
  · intro t ht i x
    obtain ⟨S, hS, hs⟩ := slab ⟨ht.1.le, ht.2⟩
    exact (((hs.velocity i).deriv [] t ⟨ht.1.le, hS.1.le⟩ x).hasDerivAt
      (Icc_mem_nhds ht.1 hS.1)).differentiableAt
  · intro i z hz
    obtain ⟨S, hS, hs⟩ := slab ⟨hz.1.1.le, hz.1.2⟩
    have hc : ContinuousAt (Function.uncurry (hydroTime S (component u i))) z :=
      ((hs.velocity i).time.continuous []).continuousAt
        (prod_mem_nhds (Icc_mem_nhds hz.1.1 hS.1) univ_mem)
    apply ContinuousAt.continuousWithinAt
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (Ioo_mem_nhds hz.1.1 hS.1)] with y hy
    exact (time_eq_dt hy (component u i) y.2).symm
  · intro t ht
    obtain ⟨S, hS, hs⟩ := slab ⟨ht.1.le, ht.2⟩
    have hts : t ∈ Icc 0 S := ⟨ht.1.le, hS.1.le⟩
    refine ⟨(hs.pressure.smooth t hts).differentiable (by simp), fun x i => ?_⟩
    have he := hs.momentum t hts x i
    rw [time_eq_dt ⟨ht.1, hS.1⟩] at he
    exact he

end BoltzmannBlowup.Fluid
