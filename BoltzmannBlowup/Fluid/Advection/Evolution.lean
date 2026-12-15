module

public import BoltzmannBlowup.Fluid.Advection.Triangle

/-!
# The inhomogeneous temperature equation on a closed interval

For §2 (`sec:regular`), `driven_component` gives spatial smoothness,
bounds on the time derivative and commutation of every spatial derivative
with the one-sided time derivative. The proof differentiates the
integrated equation satisfied by each spatial jet.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {S t : ℝ} {f : Scalar} {ψ : Vel → ℝ}

/-- Free evolution plus the response to the source. -/
def driven (ψ : Vel → ℝ) (f : Scalar) : Scalar := fun t => heat t ψ + response f t

/-- Right side of the heat equation with source. -/
def rate (θ f : Scalar) : Scalar := (3 : ℝ) • diffusion θ + f

/-- Initial value of the driven evolution. -/
theorem driven_zero (ψ : Vel → ℝ) (f : Scalar) : driven ψ f 0 = ψ := by
  rw [driven,heat_zero,response_zero,add_zero]

/-- Spatial estimates up to all orders for the driven solution. -/
theorem driven_regular (hS : 0 < S) (hp : Seed ψ) (hf : HydroRegular S f) :
    HydroRegular S (driven ψ f) :=
  regular_add (free_regular S hp) (response_regular hS hf)

/-- Spatial estimates for the time derivative of the driven solution. -/
theorem rate_regular {θ : Scalar} (hθ : HydroRegular S θ) (hf : HydroRegular S f) :
    HydroRegular S (rate θ f) :=
  regular_add (regular_scale (regular_diffusion hθ) 3) hf

private theorem lap_add {g h : Vel → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    lap (g + h) = lap g + lap h := by
  unfold Pressure.lap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Expansion.coordinate_add hg hh [i,i]

/-- Evolution in integral form, including the initial value. -/
theorem driven_integrated (hS : 0 < S) (hp : Slice ψ) (hf : HydroRegular S f)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    driven ψ f t x = ψ x + ∫ s in Icc 0 t, rate (driven ψ f) f s x := by
  have he (s : ℝ) (hs : s ∈ Icc 0 t) :
      rate (driven ψ f) f s x =
        (3 * heat s (lap ψ) x + 3 * lap (response f s) x) + f s x := by
    have hs' : s ∈ Icc 0 S := Icc_subset_Icc le_rfl ht.2 hs
    have hj := (response_regular hS hf).smooth s hs'
    change 3 * lap (heat s ψ + response f s) x + f s x = _
    rw [lap_add (heat_slice hp _).smooth hj,heat_lap hp,Pi.add_apply,mul_add]
  have hi : IntegrableOn (fun s => 3 * heat s (lap ψ) x) (Icc 0 t) :=
    (continuous_const.mul (heat_time_continuous hp.laplacian x)).integrableOn_Icc
  have hj : IntegrableOn (fun s => 3 * lap (response f s) x) (Icc 0 t) :=
    (((regular_scale (regular_diffusion (response_regular hS hf)) 3).time_cont [] x).mono
      (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc
  have hk : IntegrableOn (fun s => f s x) (Icc 0 t) :=
    ((hf.time_cont [] x).mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc
  have hij : IntegrableOn (fun s => 3 * heat s (lap ψ) x + 3 * lap (response f s) x)
      (Icc 0 t) := hi.integrable.add hj.integrable
  rw [setIntegral_congr_fun measurableSet_Icc he,
    integral_add hij hk,integral_add hi hj,
    ← response_integrated hf ht,← heat_integrated hp ht.1,driven,Pi.add_apply]
  ring

/-- Propagation of spatial jets, with both the source and the data differentiated. -/
theorem driven_word (hp : Slice ψ) (hf : HydroRegular S f) (ht : t ∈ Icc 0 S)
    (l : List Idx) :
    xDeriv l (driven ψ f t) = driven (xDeriv l ψ) (jet l f) t := by
  have hb := bounded_of_regular hf
  have hd : ContDiff ℝ ∞ (response f t) := (response_control hb ht).contDiff
  change xDeriv l (fun x => heat t ψ x + response f t x) = _
  rw [Expansion.coordinate_add (heat_slice hp t).smooth hd,
    heat_word hp,response_word hb ht]
  rfl

/-- Applying a spatial derivative to the evolution rate. -/
theorem rate_word (hS : 0 < S) (hp : Seed ψ) (hf : HydroRegular S f)
    (ht : t ∈ Icc 0 S) (l : List Idx) :
    xDeriv l (rate (driven ψ f) f t) =
      rate (driven (xDeriv l ψ) (jet l f)) (jet l f) t := by
  have hd := (driven_regular hS hp hf).smooth _ ht
  change xDeriv l (fun x => 3 * lap (driven ψ f t) x + f t x) = _
  rw [Expansion.coordinate_add (contDiff_const.mul (Pressure.smooth_lap hd)) (hf.smooth _ ht),
    Expansion.coordinate_scale (Pressure.smooth_lap hd),word_lap hd,
    driven_word (seed_slice hp) hf ht]
  rfl

/-- One-sided time derivatives of all spatial jets. -/
theorem driven_deriv (hS : 0 < S) (hp : Seed ψ) (hf : HydroRegular S f)
    (l : List Idx) (ht : t ∈ Icc 0 S) (x : Vel) :
    HasDerivWithinAt (fun s => xDeriv l (driven ψ f s) x)
      (xDeriv l (rate (driven ψ f) f t) x) (Icc 0 S) t := by
  have hc := (rate_regular (driven_regular hS hp hf) hf).time_cont l x
  have he (s : ℝ) (hs : s ∈ Icc 0 S) :
      xDeriv l (driven ψ f s) x =
        xDeriv l ψ x + ∫ r in Icc 0 s, xDeriv l (rate (driven ψ f) f r) x := by
    rw [driven_word (seed_slice hp) hf hs,driven_integrated hS
      ((seed_slice hp).word l) (regular_word hf l) hs]
    refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
    rw [rate_word hS hp hf (Icc_subset_Icc le_rfl hs.2 hr)]
  exact ((derivWithin_timeIntegral hc ht).const_add (xDeriv l ψ x)).congr he (he t ht)

/-- The heat equation holds at each point, including both endpoints. -/
theorem driven_equation (hS : 0 < S) (hp : Seed ψ) (hf : HydroRegular S f)
    (ht : t ∈ Icc 0 S) :
    hydroTime S (driven ψ f) t = rate (driven ψ f) f t :=
  funext fun x => (driven_deriv hS hp hf [] ht x).derivWithin (uniqueDiffOn_Icc hS t ht)

/-- Closed-slab regularity of the solution, including the time derivative. -/
theorem driven_component (hS : 0 < S) (hp : Seed ψ) (hf : HydroRegular S f) :
    HydroComponent S (driven ψ f) := by
  have hd := driven_regular hS hp hf
  refine ⟨hd,(rate_regular hd hf).congr (fun _ ht => driven_equation hS hp hf ht),
    fun l t ht x => ?_⟩
  rw [driven_equation hS hp hf ht]
  exact driven_deriv hS hp hf l ht x

end BoltzmannBlowup.Fluid.Thermal.Advection
