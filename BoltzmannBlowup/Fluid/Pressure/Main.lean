module

public import BoltzmannBlowup.Fluid.Pressure.Classical
public import BoltzmannBlowup.Fluid.Pressure.Harmonic

/-!
# Classical and strong formulations of the fluid input

The smooth representatives in `eq:NS`, continuous in all Hᵐ on
closed subintervals before blow-up, give exactly the regular solution
used in `sec:regular`. We recover the single square-integrable pressure
gauge on every slab, including the bounds on its time derivative.
There is no assumption on the time dependence or behaviour at infinity
of the pressure in the original pointwise equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open BoltzmannBlowup.Fluid.Regular

variable {ν S T : ℝ} {u : Field}

/-- Predicted time derivative of the tensor square. -/
def rateTensor (ν : ℝ) (u : Field) (i j : Idx) : Scalar :=
  rate ν u i * component u j + component u i * rate ν u j

/-- Predicted time derivative of the canonical pressure. -/
def ratePressure (ν : ℝ) (u : Field) : Scalar :=
  ∑ i, ∑ j, solve i j (rateTensor ν u i j)

/-- The derivative of each tensor entry satisfies the same source
conditions as the tensor entry. -/
theorem Velocity.rateTensor_reg (h : Velocity S u) (ν : ℝ) (i j : Idx) :
    Source S (rateTensor ν u i j) :=
  (source_mul (h.rate_reg ν i) (h.reg j)).add (source_mul (h.reg i) (h.rate_reg ν j))

/-- Sobolev regularity of the pressure derivative. -/
theorem Velocity.ratePressure_reg (h : Velocity S u) (ν : ℝ) :
    SobolevSlab S (ratePressure ν u) :=
  SobolevSlab.sum fun i => SobolevSlab.sum fun j => (h.rateTensor_reg ν i j).solve_slab i j

/-- Applying the pressure operator to the product rule gives the
integrated equation for the pressure. -/
theorem pressure_evolves (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T) :
    Evolves S (pressure u) (ratePressure ν u) := by
  have hu := velocity h hS
  have he (i j : Idx) : Evolves S (component u i * component u j) (rateTensor ν u i j) :=
    (velocity_evolves h hS i).mul (velocity_evolves h hS j)
      (hu.reg i) (hu.reg j) (hu.rate_reg ν i) (hu.rate_reg ν j)
  have hs (i j : Idx) := (hu.rateTensor_reg ν i j).solve_slab i j
  exact Evolves.sum (fun i => Evolves.sum
    (fun j => (he i j).solve (hu.tensor i j) (hu.rateTensor_reg ν i j) i j) (hs i))
    (fun i => SobolevSlab.sum (hs i))

/-- The canonical pressure produces the closed-slab classical equations
and all coefficient bounds for the same velocity. -/
theorem canonical (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T) :
    NavierStokes ν S u (pressure u) := by
  have hu := velocity h hS
  have he := velocity_evolves h hS
  refine ⟨fun i => (he i).component (hu.reg i) (hu.rate_reg ν i) hS.1,
    (pressure_evolves h hS).component hu.pressure_reg (hu.ratePressure_reg ν) hS.1,
    h.compact, fun t ht => h.div t ⟨ht.1, ht.2.trans_lt hS.2⟩, fun t ht x i => ?_⟩
  rw [(he i).time_eq (hu.rate_reg ν i) hS.1 ht]
  exact hu.momentum ht ν i x

end BoltzmannBlowup.Fluid.Pressure

namespace BoltzmannBlowup.Fluid

variable {ν T : ℝ} {u : Field}

/-- The square-integrable pressure is unique on a fixed time slab. -/
theorem NavierStokes.pressure_unique {S : ℝ} {p q : Pressure.Scalar}
    (hp : NavierStokes ν S u p) (hq : NavierStokes ν S u q) :
    EqOn p q (Icc 0 S) := by
  intro t ht
  have hd := (hp.pressure.smooth t ht).differentiable (by simp)
  have he := (hq.pressure.smooth t ht).differentiable (by simp)
  apply sub_eq_zero.mp
  refine Pressure.constant_zero (hd.sub he) ((hp.pressure.memLp_two ht []).sub
    (hq.pressure.memLp_two ht [])) fun i => ?_
  rw [Pressure.D_sub hd he, sub_eq_zero]
  funext x
  exact add_left_cancel ((hp.momentum t ht x i).trans (hq.momentum t ht x i).symm)

/-- Reconstruction of the pressure and time derivatives used in §2
from the ordinary classical assumptions of §1. -/
theorem ClassicalFlow.strongFlow (h : ClassicalFlow ν T u) : StrongFlow ν T u :=
  ⟨Pressure.pressure u, fun _ hS => Pressure.canonical h hS⟩

/-- Equivalence of the two formulations, for arbitrary viscosity and
positive lifespan. -/
theorem classicalFlow_iff_strongFlow (hT : 0 < T) :
    ClassicalFlow ν T u ↔ StrongFlow ν T u :=
  ⟨ClassicalFlow.strongFlow, fun h => h.classicalFlow hT⟩

/-- The viscosity-two hypothesis of the manuscript is unchanged by
using the canonical pressure representative. -/
theorem classicalFlow_iff_NS (hT : 0 < T) : ClassicalFlow 2 T u ↔ NS T u :=
  classicalFlow_iff_strongFlow hT

end BoltzmannBlowup.Fluid
