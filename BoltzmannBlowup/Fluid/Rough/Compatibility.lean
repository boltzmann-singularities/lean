module

public import BoltzmannBlowup.Fluid.Rough.Weak

/-!
# Compatibility with classical representatives

We recover the classical norm of a profile difference in `eq:profile`
and of an error in `eq:match` whenever both inputs are smooth. In
particular every classical profile satisfies the rough hypothesis.

Remark 2 after Theorem 1. Main declarations
`error_classical`, `classical_distance`, `of_smooth`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {T t : ℝ} {w v : Field}

/-- The spatial derivative columns of a time-dependent classical field. -/
def derivative (w : Field) : Gradient := fun t i => spatialDerivative i (w t)

/-- On smooth slices, the comparison with a classical target is the
graph of the derivative of the rescaled physical difference. -/
theorem error_classical (hv : MemX (v t)) (hw : MemX (w t)) (T : ℝ) :
    error T v w (derivative w) t =
      classical (rescale (ell T t) (v t - w t)) := by
  unfold error
  rw [classical_scale hv.differentiable, classical_scale (hv.sub hw).differentiable,
    classical_sub hv.differentiable hw.differentiable]
  refine Prod.ext (rescale_sub _ _ _).symm ?_
  funext i x
  exact (smul_sub _ _ _).symm

/-- The rough distance coincides with the sum norm of the classical
difference for two rescalings of a smooth profile. -/
theorem classical_distance (hw : Profile T w) {r a s b : ℝ}
    (hr : r ∈ scaleRange T) (ha : a ∈ scaleRange T) (hs : s ∈ profileWindow)
    (hb : b ∈ profileWindow) :
    size (path T w (derivative w) r s - path T w (derivative w) a b) =
      xNorm (profilePath T w r s - profilePath T w a b) := by
  have h := hw.mem _ (profile_time hr hs)
  have h' := hw.mem _ (profile_time ha hb)
  unfold profilePath
  rw [← size_classical, classical_sub (h.rescale hr.1).differentiable
    (h'.rescale ha.1).differentiable, classical_scale h.differentiable,
    classical_scale h'.differentiable]
  rfl

/-- The weak target class contains all the smooth solenoidal profiles. -/
theorem of_smooth (hw : Profile T w) : RoughProfile T w (derivative w) := by
  refine ⟨fun t ht => finite_classical (hw.mem t ht),
    fun t ht => weak_classical ((hw.mem t ht).1.of_le (by simp)),
    fun t ht => .of_forall (hw.div t ht), ?_, ?_, hw.lower⟩
  · intro r hr s hs
    refine (hw.continuous r hr s hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (classical_distance hw hr hr hb hs).symm
  · intro δ hδ
    obtain ⟨R, hR, h⟩ := hw.net δ hδ
    refine ⟨R, hR, fun r hr => ?_⟩
    obtain ⟨a, ha, he⟩ := h r hr
    refine ⟨a, ha, fun s hs => ?_⟩
    rw [classical_distance hw hr (hR a ha) hs hs]
    exact he s hs

end BoltzmannBlowup.Fluid.Rough
