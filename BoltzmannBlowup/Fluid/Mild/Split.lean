module

public import BoltzmannBlowup.Fluid.Mild.Positive

/-!
# The attenuated pulse and signed remainder equation

Section 5, `eq:split`, `eq:control`, `eq:remainder`. Subtraction of
the two signed collision equations and of the characteristic equation
for A gives the exact equation for R with zero initial value.
The main declarations are `Damped.source_integrable` and `Damped.mild`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- The right hand side in (5.4), before the linear damping is subtracted. -/
def forcing (F G : Gas) : Gas := fun t x v =>
  Qplus ((F - G) t x) ((F + G) t x) v - G t x v * rho (F - G) t x

variable {ε T U B C c δ : ℝ} {F G H R S : Gas} {bounded : Bool}

/-- Zero initial remainder in the exact decomposition. -/
theorem Initial.zero (hi : Initial ε T G H F) (x v : Vel) :
    remainder ε T G H F 0 x v = 0 := by
  have hp := pulse_mul_factor ε T H F 0 x v
  rw [factor_zero, mul_one] at hp
  simp only [remainder, Pi.sub_apply, hp, hi x v]
  ring

/-- Pointwise nonnegativity and comparison with the compensated free pulse. -/
theorem pulse_le (hh : Pulse.Bounds ε T δ bounded H)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ F t x v)
    {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    0 ≤ pulse ε T H F t x v ∧ |pulse ε T H F t x v| ≤ Real.exp (T / ε ^ 2) * H t x v := by
  have h : 0 ≤ pulse ε T H F t x v := mul_nonneg (hh.nonneg _ _ _) (Real.exp_pos _).le
  rw [abs_of_nonneg h, ← pulse_mul_factor ε T H F]
  exact ⟨h,le_mul_of_one_le_right h (factor_one hp ht _ _ _)⟩

/-- The first bound of (5.3). -/
theorem Positive.pulse_bound (hf : Positive ε T U B c G H F)
    (hh : Pulse.Bounds ε T δ bounded H) :
    Control U (narrow ε T decayP) (pulse ε T H F) (Real.exp (T / ε ^ 2) * δ) := by
  intro t ht x v
  rw [mul_assoc]
  exact (pulse_le hh (fun s hs y z => (hf.positive s hs y z).le) ht x v).2.trans
    (mul_le_mul_of_nonneg_left (hh.value _ _ _) (Real.exp_pos _).le)

/-- The strengthened pulse estimate on the bounded-density branch. -/
theorem Positive.improved (hf : Positive ε T U B c G H F)
    (hh : Pulse.Bounds ε T δ bounded H) (hb : bounded = true) :
    Control U (narrow ε T (3 + 1 / 512)) (pulse ε T H F) (Real.exp (T / ε ^ 2) * δ) := by
  intro t ht x v
  rw [mul_assoc]
  exact (pulse_le hh (fun s hs y z => (hf.positive s hs y z).le) ht x v).2.trans
    (mul_le_mul_of_nonneg_left (hh.improved hb _ _ _) (Real.exp_pos _).le)

namespace KernelBounds

/-- The attenuated pulse remains continuous on the closed slab. -/
theorem pulse_joint (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hh : Pulse.Bounds ε T δ bounded H) :
    Joint (Icc 0 U) (pulse ε T H F) :=
  ContinuousOn.mul (free_joint hh _) (continuousOn_const.sub
    (ContinuousOn.const_mul (h.action_joint hε hB hf) _)).rexp

/-- Transport of the attenuated pulse is governed solely by the loss. -/
theorem pulse_flow (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hh : Pulse.Bounds ε T δ bounded H) :
    Flow ε T U (pulse ε T H F)
      (fun t x v => -(ε ^ 2)⁻¹ * (rho F t x * pulse ε T H F t x v)) := by
  intro t ht y v
  have hc := ((h.density_source hε hB hf).integral_flow ε ht y v).const_mul ((ε ^ 2)⁻¹)
  have hd := (hc.const_sub (T / ε ^ 2)).exp.const_mul (H 0 y v)
  simp only [pulse, free_line hh, action_eq_transportIntegral]
  convert hd using 1
  ring

/-- The forcing on the right hand side of (5.4) is well defined and
integrable along every characteristic. -/
theorem forcing_source (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hg : Weighted ε T U B G) :
    Source T U (forcing F G) :=
  (h.gain_source hε (add_nonneg hB hB) (add_nonneg hB hB) (hf.sub hg) (hf.add hg)).sub
    (hg.mul_source hB (h.density_source hε (add_nonneg hB hB) (hf.sub hg)))

/-- Algebraic cancellation giving the damped equation (5.4). -/
theorem remainder_damped (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Solution ε T U B F) (hg : Solution ε T U B G)
    (hh : Pulse.Bounds ε T δ bounded H) :
    Damped ε T U F (remainder ε T G H F) (forcing F G) := by
  refine ⟨(hf.weighted.joint.sub hg.weighted.joint).sub
    (h.pulse_joint hε hB hf.weighted hh),
    (h.forcing_source hε hB hf.weighted hg.weighted).integrable ε, ?_⟩
  intro t ht y v
  have hd := ((hf.derivative t ht y v).sub (hg.derivative t ht y v)).sub
    (h.pulse_flow hε hB hf.weighted hh t ht y v)
  rw [h.signed_sub hB hf.weighted hg.weighted ht] at hd
  convert hd using 1
  · rfl
  simp only [forcing, remainder, Pi.sub_apply]
  ring

end KernelBounds

/-- The damped right hand side inherits integrability from the forcing
and density along each trajectory. -/
theorem Damped.source_integrable (d : Damped ε T U F R S) (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hB : 0 ≤ B) (hf : Weighted ε T U B F) (y v : Vel) :
    IntegrableOn (fun t => (ε ^ 2)⁻¹ * (S t (freeX ε t y v) v -
      rho F t (freeX ε t y v) * R t (freeX ε t y v) v)) (Icc 0 U) :=
  ((d.integrable y v).sub (IntegrableOn.mul_continuousOn
    ((h.density_source hε hB hf).integrable ε y v) (d.joint.line ε y v)
    isCompact_Icc)).const_mul _

/-- Integral form of the damped equation with zero data. -/
theorem Damped.mild (d : Damped ε T U F R S) (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    (hi : ∀ y v, R 0 y v = 0) (t : ℝ) (ht : t ∈ Icc 0 U) (y v : Vel) :
    R t (freeX ε t y v) v = ∫ s in Icc 0 t,
      (ε ^ 2)⁻¹ * (S s (freeX ε s y v) v - rho F s (freeX ε s y v) * R s (freeX ε s y v) v) := by
  simpa only [hi, zero_add] using
    d.flow.mild hT d.joint (d.source_integrable h hε hB hf) t ht y v

end BoltzmannBlowup.Fluid.Mild
