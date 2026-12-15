module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveView
public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveReaction
public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveDefect

/-!
# Transport invariance of the defect and the phase-space reaction bound

For the positivity assertion in §2 (`sec:regular`, `eq:approx`), the
velocity-wise contact estimate integrates over space for H² data.
The result, `phase_reaction`, also holds in free coordinates because
projection onto the physical constraint commutes with the phase shear.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Positive

variable {ε B : ℝ}

/-- The zeroth component of a spatial H² state. -/
def state : X →L[ℝ] State :=
  (PiLp.proj 2 (fun _ : Index => State) base).comp graphRange.topologicalClosure.subtypeL

/-- The free transport isometry on the undifferentiated component. -/
def pull (a : ℝ) : State →ₗᵢ[ℝ] State :=
  Lp.compMeasurePreservingₗᵢ ℝ (shear a) (shear_volume a)

/-- Transport and selection of the zeroth component commute. -/
theorem state_shift (a : ℝ) (u : X) : state (equation.shift a u) = pull a (state u) := rfl

/-- The signed error commutes with free transport because the obstacle
depends only on velocity. -/
theorem residual_pull (hε : 0 < ε) (a : ℝ) (u : State) :
    residual hε (pull a u) = pull a (residual hε u) := by
  have he (v : State) : pull a v =ᵐ[phaseVolume] v ∘ shear a :=
    Lp.coeFn_compMeasurePreserving v (shear_volume a)
  apply Lp.ext
  refine (residual_ae _ _).trans ?_
  refine EventuallyEq.trans ?_ ((he (residual hε u)).trans
    ((shear_volume a).quasiMeasurePreserving.ae_eq_comp (residual_ae hε u))).symm
  filter_upwards [he u] with z hz
  simp only [error,hz,Function.comp_def]
  rfl

/-- The squared defect is independent of the choice of free coordinates. -/
theorem defect_pull (hε : 0 < ε) (a : ℝ) (u : State) :
    defect hε (pull a u) = defect hε u := by
  rw [defect,defect,residual_pull,LinearIsometry.norm_map]

/-- Integrate the contact estimate in space using the uniform bound on
velocity slices obtained from the spatial Sobolev embedding. -/
theorem phase_reaction (hε : 0 < ε) (u : X) (hb : pointConstant * ‖u‖^2 ≤ B) :
    2 * ⟪residual hε (state u),state (equation.source ε u)⟫ ≤
      growth ε B * defect hε (state u) := by
  let f := X.eval u
  let g := (2 / ε^2) • linear f + ε⁻¹ • collision f f
  have hs : Represents g (equation.source ε u).val := source_rep (X.rep u) _
  have he : ⟪residual hε (state u),state (equation.source ε u)⟫ =
      ∫ z, error ε (state u) z * g z ∂phaseVolume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [residual_ae hε (state u),hs.base_eq] with z hz hg
    change ⟪residual hε (state u) z,(equation.source ε u).val base z⟫ = _
    rw [Real.inner_apply,hz,hg]
  have hw := error_bound hε (state u)
  have hi := hw.mul hs.square
  rw [he,defect_integral,integral_prod _ hi,integral_prod _ hw.int,
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (hi.integral_prod_left.const_mul _) (hw.int.integral_prod_left.const_mul _)
  filter_upwards [(X.rep u).velocity_bound] with x hx
  exact velocity_reaction hε (hx.widen hb)

/-- Same rate inequality in material coordinates. -/
theorem material_reaction (hε : 0 < ε) (u : ℝ → X) (t : ℝ)
    (hb : pointConstant * ‖u t‖^2 ≤ B) :
    2 * ⟪residual hε (state (equation.material ε u t)),
      state (equation.vector ε t (equation.material ε u t))⟫ ≤
      growth ε B * defect hε (state (equation.material ε u t)) := by
  rw [equation.vector_material,Dynamics.material,state_shift,state_shift,residual_pull,
    LinearIsometry.inner_map_map,defect_pull]
  exact phase_reaction hε _ hb

end Positive

end BoltzmannBlowup.Fluid.H2
