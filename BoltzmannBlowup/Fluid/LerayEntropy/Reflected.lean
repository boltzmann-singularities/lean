module

public import BoltzmannBlowup.Fluid.LerayEntropy.RefKernel
public import BoltzmannBlowup.Fluid.Basic

/-!
# The two velocities in reflection coordinates

This proves the angular kernel conversion of Remark 4,
`sec:conclude`, including both outgoing velocities and the incoming
partner integral. At zero relative velocity the axis may be fixed
arbitrarily because both outgoing velocities equal the incoming ones.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

/-- The set of unit reflection normals. -/
abbrev Normal := ↥(sphere (0 : Vel) 1)

/-- Surface measure, with total mass 4π. -/
abbrev area : Measure Normal := (volume : Measure Vel).toSphere

/-- Direction of relative velocity, with a fixed choice at the origin. -/
def incomingUnit (z : Vel) := if z = 0 then axis 0 else ‖z‖⁻¹ • z

/-- Kernel against surface area in the reflection-normal variable. -/
def b (z : Vel) (ω : Normal) := kernel (incomingUnit z) ω.val

/-- The first outgoing velocity in reflection coordinates. -/
def first (v w : Vel) (ω : Normal) := v - ⟪v-w,ω.val⟫ • ω.val

/-- The second outgoing velocity in reflection coordinates. -/
def second (v w : Vel) (ω : Normal) := w + ⟪v-w,ω.val⟫ • ω.val

/-- The chosen incoming direction is unit at every velocity. -/
theorem incoming_unit (z : Vel) : ‖incomingUnit z‖ = 1 := by
  by_cases hz : z = 0
  · simp [incomingUnit,hz,axis,EuclideanSpace.single,PiLp.norm_single]
  rw [incomingUnit,ite_eq_right hz,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- The incoming direction is Borel, including its value at zero. -/
theorem incoming_measurable : Measurable incomingUnit := by
  unfold incomingUnit
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

/-- Joint measurability of the reflection kernel. -/
theorem b_measurable : Measurable (Function.uncurry b) := by
  have hm := incoming_measurable
  unfold Function.uncurry b kernel
  fun_prop

/-- Nonnegativity of the kernel. -/
theorem b_nonneg (z : Vel) (ω : Normal) : 0 ≤ b z ω := by
  unfold b kernel
  positivity

/-- Recover the physical relative velocity. -/
theorem incoming_smul (z : Vel) : ‖z‖ • incomingUnit z = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [incomingUnit,ite_eq_right hz,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

/-- The two descriptions produce the same outgoing relative velocity. -/
theorem relative (z : Vel) (ω : Normal) :
    ‖z‖ • reflect (incomingUnit z) ω.val = reflect z ω.val := by
  have he := congrArg (fun y => ⟪y,ω.val⟫) (incoming_smul z)
  simp only [real_inner_smul_left] at he
  rw [reflect,reflect,smul_sub,incoming_smul,← mul_smul,mul_left_comm,he]

/-- The complete outgoing pair in the two parametrizations. -/
theorem pair (v w : Vel) (ω : Normal) :
    (postV v w (reflect (incomingUnit (v-w)) ω.val),
      postW v w (reflect (incomingUnit (v-w)) ω.val)) =
      (first v w ω,second v w ω) := by
  rw [postV,postW,relative,reflect,first,second]
  exact Prod.ext (by dsimp; module) (by dsimp; module)

/-- Angular averages of all measurable real-valued observations of the outgoing pair
agree. No density or integrability assumptions on the observation are needed. -/
theorem angular (v w : Vel) {f : Vel × Vel → ℝ} (hf : Measurable f) :
    (∫ ω, b (v-w) ω * f (first v w ω,second v w ω) ∂area) =
      ∫ σ, f (postV v w σ.val,postW v w σ.val) ∂scattering := by
  let g (σ : Vel) := f (postV v w σ,postW v w σ)
  have hg : Measurable g := hf.comp (show Measurable
    (fun σ : Vel => (postV v w σ,postW v w σ)) by unfold postV postW; fun_prop)
  have hm : Measurable (fun ω => ENNReal.ofReal (b (v-w) ω)) :=
    (b_measurable.comp (f := fun ω => (v-w,ω)) (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he := integral_reflect (incoming_unit (v-w)) hg
  change (∫ ω, g (reflect (incomingUnit (v-w)) ω.val)
    ∂area.withDensity (fun ω => ENNReal.ofReal (b (v-w) ω))) = _ at he
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simp only [g,ENNReal.toReal_ofReal (b_nonneg _ _),smul_eq_mul,pair] at he
  exact he

/-- Ordered collision integral including the incoming partner velocity. -/
theorem collision (v : Vel) {f : Vel × Vel × Vel → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p : CollisionSpace =>
      f (p.1,postV v p.1 p.2.val,postW v p.1 p.2.val)) collisionMeasure) :
    (∫ p, f (p.1,postV v p.1 p.2.val,postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫ w, ∫ ω, b (v-w) ω * f (w,first v w ω,second v w ω) ∂area := by
  change Integrable _ (volume.prod scattering) at hi
  erw [integral_prod _ hi]
  refine integral_congr_ae <| ae_of_all _ fun w => ?_
  exact (angular v w (f := fun p => f (w,p)) (hf.comp
    (measurable_const.prodMk measurable_id))).symm
end BoltzmannBlowup.Fluid.Reflection
