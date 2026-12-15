module

public import BoltzmannBlowup.Fluid.Pressure.Coordinates
public import BoltzmannBlowup.Fluid.Pressure.Fubini

/-!
# The canonical pressure and acceleration

For `sec:regular`, the stress form of convection in `eq:NS` lets us reconstruct
a square-integrable pressure from the velocity alone. Its Poisson
equation ensures that the acceleration defined with this gauge is
divergence free. No pressure condition at infinity is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open BoltzmannBlowup.Fluid.Regular

/-- Velocity regularity and the divergence equation on a closed slab. -/
structure Velocity (S : ℝ) (u : Field) : Prop where
  /-- Spatially smooth representatives, continuous in every Sobolev order. -/
  reg : ∀ i, SobolevSlab S (component u i)
  /-- Vanishing spatial divergence as a function identity. -/
  div : ∀ t ∈ Icc 0 S, ∑ i, D i (component u i t) = 0

/-- Pressure built by summing the ordered double Riesz contributions. -/
def pressure (u : Field) : Scalar :=
  ∑ i, ∑ j, solve i j (component u i * component u j)

/-- Divergence of the quadratic tensor. -/
def flux (u : Field) (i : Idx) : Scalar :=
  ∑ j, dx j (component u i * component u j)

/-- Eulerian time derivative of velocity predicted by the
square-integrable pressure gauge. -/
def rate (ν : ℝ) (u : Field) (i : Idx) : Scalar :=
  ν • (∑ j, dx j (dx j (component u i))) - flux u i - dx i (pressure u)

variable {S T t ν : ℝ} {u : Field}

/-- The classical assumptions restrict to each compact slab. -/
theorem velocity (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T) : Velocity S u := by
  refine ⟨h.velocity S hS, fun t ht => ?_⟩
  funext x
  rw [Finset.sum_apply]
  exact h.div t ⟨ht.1, ht.2.trans_lt hS.2⟩ x

namespace Velocity

/-- Each tensor entry has the integrability needed in the Fourier formula. -/
theorem tensor (h : Velocity S u) (i j : Idx) :
    Source S (component u i * component u j) := source_mul (h.reg i) (h.reg j)

/-- The pressure is continuous in every spatial Sobolev order. -/
theorem pressure_reg (h : Velocity S u) : SobolevSlab S (pressure u) :=
  SobolevSlab.sum fun i => SobolevSlab.sum fun j => (h.tensor i j).solve_slab i j

/-- The flux is continuous in every spatial Sobolev order. -/
theorem flux_reg (h : Velocity S u) (i : Idx) : SobolevSlab S (flux u i) :=
  SobolevSlab.sum fun j => (h.tensor i j).toSobolevSlab.coord j

/-- The acceleration is continuous in every spatial Sobolev order. -/
theorem rate_reg (h : Velocity S u) (ν : ℝ) (i : Idx) : SobolevSlab S (rate ν u i) :=
  (((SobolevSlab.sum fun j => ((h.reg i).coord j).coord j).scale ν).sub
    (h.flux_reg i)).sub (h.pressure_reg.coord i)

/-- The two convection formulas coincide by incompressibility. -/
theorem flux_eq (h : Velocity S u) (ht : t ∈ Icc 0 S) (i : Idx) (x : Vel) :
    flux u i t x = ∑ j, u t x j * xDeriv [j] (component u i t) x := by
  have he (j : Idx) : dx j (component u i * component u j) t x =
      u t x j * xDeriv [j] (component u i t) x +
      u t x i * D j (component u j t) x := by
    have hp := congrFun (D_mul ((h.reg i).smooth t ht) ((h.reg j).smooth t ht) j) x
    exact hp.trans (congrArg (· + u t x i * D j (component u j t) x)
      (mul_comm (xDeriv [j] (component u i t) x) (u t x j)))
  simp only [flux, Finset.sum_apply, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_apply, h.div t ht, Pi.zero_apply, mul_zero, add_zero]

/-- The canonical acceleration gives the spatial momentum balance. -/
theorem momentum (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) (i : Idx) (x : Vel) :
    rate ν u i t x + (∑ j, u t x j * xDeriv [j] (component u i t) x) +
      xDeriv [i] (pressure u t) x =
      ν * ∑ j, xDeriv [j,j] (component u i t) x := by
  rw [← h.flux_eq ht, rate]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  change ν * (∑ j, xDeriv [j,j] (component u i t) x) - flux u i t x -
    xDeriv [i] (pressure u t) x + _ + _ = _
  ring

/-- Divergence of the stress plus the pressure Laplacian vanishes. -/
theorem poisson (h : Velocity S u) (ht : t ∈ Icc 0 S) :
    lap (pressure u t) = -(∑ i, D i (flux u i t)) := by
  have hs (i j : Idx) := (h.tensor i j).solve_smooth ht i j
  have he (i j : Idx) :
      lap (solve i j (component u i * component u j) t) =
      -D i (dx j (component u i * component u j) t) := by
    funext x
    rw [lap, Finset.sum_apply]
    exact (h.tensor i j).poisson ht i j x
  simp only [pressure, flux, Finset.sum_apply]
  rw [lap_sum (fun i => smooth_sum (hs i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lap_sum (hs i), D_sum (fun j => ((h.tensor i j).toSobolevSlab.coord j
    |>.smooth t ht).differentiable (by simp)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => he i j

private theorem rate_derivative (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) (i : Idx) :
    D i (rate ν u i t) =
      ν • lap (D i (component u i t)) - D i (flux u i t) - D i (D i (pressure u t)) := by
  have hs := (h.reg i).smooth t ht
  have hc := smooth_lap hs
  have hd := (h.flux_reg i).smooth t ht
  have he := smooth_D (h.pressure_reg.smooth t ht) i
  simp only [rate, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  change D i (ν • lap (component u i t) - flux u i t - D i (pressure u t)) = _
  have hv : ContDiff ℝ ∞ (ν • lap (component u i t)) :=
    (contDiff_const (c := ν)).mul hc
  rw [D_sub (g := ν • lap (component u i t) - flux u i t) ((hv.sub hd).differentiable (by simp)) (he.differentiable (by simp)),
    D_sub (hv.differentiable (by simp)) (hd.differentiable (by simp)), D_scale hc, D_lap hs]

/-- The canonical acceleration preserves incompressibility. -/
theorem rate_div (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) :
    ∑ i, D i (rate ν u i t) = 0 := by
  simp_rw [h.rate_derivative ht ν]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← lap_sum (fun i => smooth_D ((h.reg i).smooth t ht) i), h.div t ht, lap_zero,
    smul_zero, zero_sub, ← h.poisson ht]
  exact sub_self _

end Velocity

end BoltzmannBlowup.Fluid.Pressure
