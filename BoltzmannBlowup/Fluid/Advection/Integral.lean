module

public import BoltzmannBlowup.Fluid.Thermal.Basic
public import BoltzmannBlowup.Fluid.Pressure.Coordinates
public import BoltzmannBlowup.Fluid.Expansion.Family
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Spatial derivatives of the temperature integrals

For §2 (`sec:regular`), `Controlled.formula` and `Controlled.contDiff`
differentiate parameter integrals of spatial functions whose coordinate
derivatives have integrable bounds. This applies to the Gaussian
average, time integration, and the series of successive approximations.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → Vel → ℝ}

/-- Smooth integrands with an integrable majorant for each spatial derivative word. -/
structure Controlled (μ : Measure α) (f : α → Vel → ℝ) : Prop where
  /-- The spatial functions are almost everywhere smooth. -/
  smooth : ∀ᵐ a ∂μ, ContDiff ℝ ∞ (f a)
  /-- Evaluation is measurable in the parameter. -/
  meas : ∀ x, AEStronglyMeasurable (fun a => f a x) μ
  /-- Each spatial derivative has an integrable bound independent of position. -/
  majorant : ∀ l, ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ a ∂μ, ∀ x, |xDeriv l (f a) x| ≤ b a

namespace Controlled

variable (h : Controlled μ f)
include h

/-- The bound of order zero gives integrability. -/
theorem integrable (x : Vel) : Integrable (fun a => f a x) μ := by
  obtain ⟨b,hb,he⟩ := h.majorant []
  refine hb.mono' (h.meas x) ?_
  filter_upwards [he] with a ha
  rw [Real.norm_eq_abs]
  exact ha x

/-- A coordinate derivative preserves control. -/
theorem coord (i : Idx) : Controlled μ (fun a => D i (f a)) := by
  refine ⟨h.smooth.mono fun _ hs => Pressure.smooth_D hs i,fun x => ?_,fun l => ?_⟩
  · have hd := Classical.derivative_measurable
      (h.smooth.mono fun _ hs => hs.differentiable (by simp)) h.meas x
    exact hd.apply_continuousLinearMap (axis i)
  · simpa only [xDeriv_append,Pressure.D] using h.majorant (l ++ [i])

/-- Iterated spatial derivatives preserve control. -/
theorem word (l : List Idx) : Controlled μ (fun a => xDeriv l (f a)) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.coord i

private theorem derivative (x : Vel) :
    HasFDerivAt (fun y => ∫ a, f a y ∂μ) (∫ a, fderiv ℝ (f a) x ∂μ) x ∧
    Integrable (fun a => fderiv ℝ (f a) x) μ := by
  choose b hb he using fun i : Idx => h.majorant [i]
  have hd : ∀ᵐ a ∂μ, Differentiable ℝ (f a) :=
    h.smooth.mono fun _ ha => ha.differentiable (by simp)
  have hm := Classical.derivative_measurable hd h.meas x
  have hi : Integrable (fun a => ∑ i, b i a) μ :=
    integrable_finsetSum _ fun i _ => hb i
  have hh : ∀ᵐ a ∂μ, ∀ y ∈ (univ : Set Vel), ‖fderiv ℝ (f a) y‖ ≤ ∑ i, b i a := by
    filter_upwards [ae_all_iff.mpr he] with a ha
    intro y _
    refine (norm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs]
    exact ha i y
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y a => f a y) (F' := fun y a => fderiv ℝ (f a) y)
    univ_mem (Eventually.of_forall h.meas) (h.integrable x) hm hh hi ?_,
    hi.mono' hm (hh.mono fun _ ha => ha x trivial)⟩
  exact hd.mono fun _ ha y _ => (ha y).hasFDerivAt

/-- Coordinate derivatives commute with the integral to every order. -/
theorem formula (l : List Idx) :
    xDeriv l (fun x => ∫ a, f a x ∂μ) = fun x => ∫ a, xDeriv l (f a) x ∂μ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    obtain ⟨hd,hi⟩ := (h.word l).derivative x
    simp only [xDeriv,ih]
    rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]

/-- The integrated function is smooth. -/
theorem contDiff : ContDiff ℝ ∞ (fun x => ∫ a, f a x ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (fun x => ∫ a, f a x ∂μ) from
      fun x => (h.derivative x).1.differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (h.derivative x).1.differentiableAt,
      fun he => False.elim (WithTop.coe_ne_top he),fun v => ?_⟩
    have he (x : Vel) : fderiv ℝ (fun y => ∫ a, f a y ∂μ) x v =
        ∑ i, v i * ∫ a, D i (f a) x ∂μ := by
      have hv := congrArg (fderiv ℝ (fun y => ∫ a, f a y ∂μ) x) (sum_axis v)
      rw [map_sum] at hv
      simp only [map_smul,smul_eq_mul] at hv
      rw [← hv]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (v i * ·) (congrFun (h.formula [i]) x)
    simp_rw [he]
    exact ContDiff.sum (fun i _ => contDiff_const.mul (ih (h.coord i)))

end Controlled

end BoltzmannBlowup.Fluid.Thermal.Advection
