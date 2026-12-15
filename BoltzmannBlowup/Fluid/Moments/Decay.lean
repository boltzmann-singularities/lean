module

public import BoltzmannBlowup.Fluid.Moments.Background
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Uniform integrability of the regular background

The assumptions on the phase decay of the family imply the two
background bounds in `eq:integrated`, simultaneously on the full
time and parameter intervals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Moments

open BoltzmannBlowup.Fluid.Regular

variable {ε V a t A : ℝ} {G : ℝ → Gas} {F : Gas}

/-- A phase weight used to integrate rapid decay. -/
def tail (z : Phase) := (1 + ‖z‖) ^ (-8 : ℝ)

/-- Its finite integral on the six-dimensional phase space. -/
theorem tail_int : Integrable tail (volume.prod volume) :=
  integrable_one_add_norm (E := Phase) (r := 8)
    (by norm_num [Phase, Vel, Module.finrank_prod])

/-- The integral of the comparison tail. -/
def tailMass := ∫ z, tail z ∂volume.prod volume

/-- The comparison tail has nonnegative mass. -/
theorem tailMass_nonneg : 0 ≤ tailMass :=
  integral_nonneg fun z => by unfold tail; positivity

/-- Rapid phase decay gives two integrable velocity moments. -/
theorem Bound.of_decay {f : Vel → Vel → ℝ} (hm : Measurable (Function.uncurry f))
    (hd : ∀ z : Phase, (1 + ‖z‖) ^ 10 * |f z.1 z.2| ≤ A) :
    Bound 2 f (A * tailMass) := by
  refine of_le hm (tail_int.const_mul A) (ae_of_all _ fun z => ?_) ?_
  · have hv : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have h₂ : bracket z.2 ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      rw [bracket_sq]
      nlinarith [norm_nonneg z.2]
    rw [phaseWeight, Real.rpow_ofNat, tail, Real.rpow_neg (by positivity), Real.rpow_ofNat,
      le_mul_inv_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
      (pow_nonneg (by positivity) 8)).trans
        ((show (1 + ‖z‖)^2 * |f z.1 z.2| * (1 + ‖z‖)^8 =
          (1 + ‖z‖)^10 * |f z.1 z.2| by ring).trans_le (hd z))
  · rw [integral_const_mul, tailMass]

/-- A smooth phase density is differentiable on every spatial slice. -/
theorem space_differentiable (hs : ContDiff ℝ ∞ (Function.uncurry (F t))) (x v : Vel) :
    DifferentiableAt ℝ (fun y => F t y v) x :=
  ((hs.differentiable (by simp) (x,v)).hasFDerivAt.comp x (f := fun y => (y,v))
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x))).differentiableAt

/-- The coordinate derivative is the phase derivative applied to a
unit vector with zero velocity component. -/
theorem dx_phase (hs : ContDiff ℝ ∞ (Function.uncurry (F t))) (i : Fin 3) (x v : Vel) :
    Pulse.dx F i t x v = fderiv ℝ (Function.uncurry (F t)) (x,v) (axis i,0) := by
  have h := (hs.differentiable (by simp) (x,v)).hasFDerivAt.comp x (f := fun y => (y,v))
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x))
  exact congrArg (fun L : Vel →L[ℝ] ℝ => L (axis i)) h.fderiv

/-- Joint continuity of the derivative in the phase variables at a fixed time. -/
theorem dx_continuous (hs : ContDiff ℝ ∞ (Function.uncurry (F t))) (i : Fin 3) :
    Continuous (Function.uncurry (Pulse.dx F i t)) := by
  have h := (hs.continuous_fderiv_apply (by simp)).comp
    (show Continuous (fun z : Phase => (z,(axis i,(0 : Vel)))) by fun_prop)
  exact h.congr fun z => (dx_phase hs i z.1 z.2).symm

/-- Derivative bound using the phase derivative of the fluctuation. -/
theorem dx_fluctuation (hs : ContDiff ℝ ∞ (Function.uncurry (F t))) (i : Fin 3) (z : Phase) :
    |Pulse.dx F i t z.1 z.2| ≤
      ‖iteratedFDeriv ℝ 1 (fun w : Phase => F t w.1 w.2 - M w.2) z‖ := by
  let R : Gas := fun s x v => F s x v - M v
  have hr : ContDiff ℝ ∞ (Function.uncurry (R t)) := hs.sub (contDiff_M.comp contDiff_snd)
  have he : Pulse.dx F i t z.1 z.2 = Pulse.dx R i t z.1 z.2 := by
    have h := (space_differentiable hs z.1 z.2).hasFDerivAt.sub_const (M z.2)
    exact congrArg (fun L : Vel →L[ℝ] ℝ => L (axis i)) h.fderiv.symm
  rw [he, dx_phase hr, norm_iteratedFDeriv_one]
  have h := (fderiv ℝ (Function.uncurry (R t)) z).le_opNorm (axis i,0)
  simp [Prod.norm_def,axis] at h
  exact h

/-- Uniform global phase bound for the background fluctuation. -/
theorem regular_phase (hG : RegularFamily ε V G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 V, Bound 2 (G a t - equilibrium) A := by
  obtain ⟨K,hK,h⟩ := hG.decay 0 10
  refine ⟨K*tailMass, mul_nonneg hK tailMass_nonneg, fun a ha t ht =>
    Bound.of_decay ((hG.phase a ha t ht).continuous.measurable.sub equilibrium_meas) ?_⟩
  intro z
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Pi.sub_apply, equilibrium]
    using h a ha t ht z

/-- Uniform global phase bound for the spatial derivatives of the background. -/
theorem regular_dx (hG : RegularFamily ε V G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 V,
      ∀ i, Bound 2 (Pulse.dx (G a) i t) A := by
  obtain ⟨K,hK,h⟩ := hG.decay 1 10
  refine ⟨K*tailMass, mul_nonneg hK tailMass_nonneg, fun a ha t ht i =>
    Bound.of_decay (dx_continuous (hG.phase a ha t ht) i).measurable ?_⟩
  intro z
  exact (mul_le_mul_of_nonneg_left (dx_fluctuation (hG.phase a ha t ht) i z)
    (by positivity)).trans (h a ha t ht z)

end BoltzmannBlowup.Fluid.Moments
