module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Identify
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Weak

/-!
# The H²_x L²_v bilinear collision estimate

This is the product estimate in §2 (`sec:regular`, `eq:approx`) at exactly
two spatial derivatives. `collision_bound` gives the phase-space
representative and the bound on its graph norm. The zeroth component
is the actual collision integral. The higher components are the weak
derivatives characterised in `Represents.weak`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {f g : Phase → ℝ} {U V : Data}

/-- Bilinear boundedness on the completed spatial Sobolev space. -/
theorem Represents.collision (hf : Represents f U) (hg : Represents g V) :
    ∃ W, Represents (Energy.collision f g) W ∧
      ‖W‖ ≤ Real.sqrt collisionConstant * ‖U‖ * ‖V‖ := by
  obtain ⟨F,hF,hu⟩ := hf.approximable
  obtain ⟨G,hG,hv⟩ := hg.approximable
  obtain ⟨W,hw,hc⟩ := collision_limit hu hv
  refine ⟨W,⟨measurable_collision hf.measurable hg.measurable,identify hf hg hu hv hw,
    fun n => Energy.collision (F n) (G n),fun n => (hF n).collide (hG n),hw⟩,?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow,mul_pow,Real.sq_sqrt collisionConstant_pos.le]

/-- A fixed absolute constant suffices for every pair of spatial H² inputs. -/
theorem collision_bound : ∃ C > (0:ℝ), ∀ {f g : Phase → ℝ} {U V : Data},
    Represents f U → Represents g V →
      ∃ W, Represents (collision f g) W ∧ ‖W‖ ≤ C * ‖U‖ * ‖V‖ :=
  ⟨Real.sqrt collisionConstant,Real.sqrt_pos.mpr collisionConstant_pos,
    fun hf hg => hf.collision hg⟩

end BoltzmannBlowup.Fluid.H2
