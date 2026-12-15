module

public import BoltzmannBlowup.Fluid.Rough.Local
public import BoltzmannBlowup.Fluid.Rough.Net

/-!
# Matching the weak target

We split the error in `eq:match` into the error against the regularised
target and the vanishing mollification error. This gives convergence
in X for the current and local H¹ convergence for the quotient in
`th:main` (iv).

Remark 2 after Theorem 1. Main declarations
`transfer_matches`, `transfer_bounded`, `transfer`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {ε T t : ℝ} {u v w : Field} {dw : Gradient} {F : Gas}

/-- The regularisation error has the prescribed weak gradient columns. -/
theorem gap_weak (hw : RoughProfile T w dw) (ht : t ∈ Ico 0 T) : Weak (gap T w dw t) := by
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  exact (weak_classical (((regular_mem hw ht).rescale hr).1.of_le (by simp))).sub
    ((hw.weak t ht).dilate hr)

/-- A comparison with the smooth target plus the regularisation error
gives the full comparison with the prescribed rough target. -/
theorem error_split (hw : RoughProfile T w dw) (ht : t ∈ Ico 0 T)
    (hv : Differentiable ℝ (rescale (ell T t) (v t - regularise T w t))) :
    error T v w dw t =
      classical (rescale (ell T t) (v t - regularise T w t)) + gap T w dw t := by
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have he : rescale (ell T t) (v t) = rescale (ell T t) (v t - regularise T w t) +
      rescale (ell T t) (regularise T w t) := by rw [rescale_sub, sub_add_cancel]
  unfold gap error
  rw [he, classical_add hv ((regular_mem hw ht).rescale hr).differentiable, add_sub_assoc]

/-- Convergence of the current transfers to the rough target in X with
the weak gradient of the actual difference. -/
theorem transfer_matches (hT : 0 < T) (hw : RoughProfile T w dw)
    (hm : Matches ε T (regularise T w) F) : RoughMatches ε T w dw F := by
  refine ⟨hm.mem, ?_, ?_, hm.rate⟩
  · intro t ht
    have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    have hv := (hm.mem t ht).rescale hr
    exact ⟨(finite_classical hv).sub ((hw.mem t ht).dilate hr),
      (weak_classical (hv.1.of_le (by simp))).sub ((hw.weak t ht).dilate hr)⟩
  · have h := hm.limit.add (gap_limit hT hw)
    rw [zero_add] at h
    refine squeeze_zero' (.of_forall fun _ => size_nonneg _) ?_ h
    filter_upwards [eventually_time hT] with t ht
    have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    have hv := ((hm.mem t ht).sub (regular_mem hw ht)).rescale hr
    rw [error_split hw ht hv.differentiable]
    exact size_add_le (finite_classical hv) (gap_mem hw ht)

/-- Convergence of the bulk velocity transfers to the rough target in
local H¹, preserving the other properties of the bounded-density option. -/
theorem transfer_bounded (hT : 0 < T) (hw : RoughProfile T w dw)
    (hb : BoundedDensity ε T (regularise T w) F) : RoughBoundedDensity ε T w dw F := by
  refine ⟨hb.bound, hb.limit, ?_, hb.third, hb.second, hb.focus⟩
  have hg := local_of_x hT (fun _ ht => gap_mem hw ht) (fun _ ht => gap_weak hw ht)
    (gap_limit hT hw)
  refine ((local_classical hb.quotient).add hg hT).congr hT ?_
  intro t ht
  have hs := ((hb.quotient 1 zero_lt_one).1 t ht).1
  exact (error_split hw ht (hs.differentiable (by simp))).symm

/-- Both singular families and the smooth comparison family satisfy the
conclusion for the rough target, with the same Knudsen sequence. -/
theorem transfer (hT : 0 < T) (hw : RoughProfile T w dw)
    (hc : FluidConclusion T u (regularise T w)) : RoughConclusion T u w dw := by
  obtain ⟨e, he, ha, ht, hf, hg⟩ := hc
  refine ⟨e, he, ha, ht, fun b => ?_, hg⟩
  obtain ⟨G, hG, h⟩ := hf b
  refine ⟨G, hG, fun n => ?_⟩
  obtain ⟨hm, hh, hb⟩ := h n
  refine ⟨transfer_matches hT hw hm, hh, ?_⟩
  cases b
  · exact hb
  · exact transfer_bounded hT hw hb

end BoltzmannBlowup.Fluid.Rough
