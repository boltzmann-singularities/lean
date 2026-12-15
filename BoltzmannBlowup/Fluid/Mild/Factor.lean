module

public import BoltzmannBlowup.Fluid.Mild.Flow

/-!
# The integrating factor for the damped equations

Section 5, `eq:split` and `eq:remainder`. The number density along
a trajectory is integrable through the focusing slice. Its primitive
gives a continuous integrating factor bounded uniformly above, increasing
on every characteristic for nonnegative gases.
The main declarations are `KernelBounds.factor_mono` and `pulse_mul_factor`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Reciprocal attenuation, the integrating factor along the free flights. -/
def factor (ε : ℝ) (F : Gas) : Gas := fun t x v =>
  Real.exp ((ε ^ 2)⁻¹ * action ε F t x v)

/-- The damping grows at a rate controlled by the integrated time weight. -/
def factorLimit (ε T U B C : ℝ) : ℝ := clock T ((ε ^ 2)⁻¹ * (B * C)) U

/-- The integrating factor is always positive. -/
theorem factor_pos (ε : ℝ) (F : Gas) (t : ℝ) (x v : Vel) :
    0 < factor ε F t x v := Real.exp_pos _

/-- The integrating factor starts at one. -/
theorem factor_zero (ε : ℝ) (F : Gas) (x v : Vel) :
    factor ε F 0 x v = 1 := by simp [factor, action]

/-- The uniform upper bound is positive. -/
theorem factorLimit_pos (ε T U B C : ℝ) : 0 < factorLimit ε T U B C :=
  clock_pos _ _ _

variable {ε T U B C : ℝ} {F H : Gas}

/-- The auxiliary gain needs no sign assumption here. -/
theorem KernelBounds.action_le (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    |action ε F t x v| ≤ B * C * ∫ s in Icc 0 U, timeWeight T s := by
  have hs := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have hi := ((h.density_source hε hB hf).integrable ε (freeX ε (-t) x v) v).mono_set hs
  have hi' : IntegrableOn (fun s => rho F s (freeX ε (s - t) x v)) (Icc 0 t) := by
    simpa only [sub_eq_add_neg, freeX_add] using hi
  have hC := h.pos
  refine abs_integral_le_integral_abs.trans (le_trans (integral_mono_ae hi'.abs
    ((integrableOn_timeWeight T 0 t).const_mul (B * C)) ?_) ?_)
  · filter_upwards [ae_regularTimes T t] with s h
    rw [mul_assoc]
    exact (KernelBounds.number ‹KernelBounds ε T U C› hB hf ⟨hs h.1,h.2⟩ _).abs_le
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrableOn_timeWeight T 0 U)
      (ae_of_all _ (timeWeight_nonneg T)) (ae_of_all _ hs)) (by positivity)

/-- The factor is uniformly bounded even for solutions of the auxiliary problem. -/
theorem KernelBounds.factor_le (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    factor ε F t x v ≤ factorLimit ε T U B C := by
  apply Real.exp_le_exp.mpr
  rw [mul_assoc ((ε ^ 2)⁻¹) (B * C)]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h.action_le hε hB hf ht x v)) (by positivity)

/-- Joint continuity of the action over the full slab. -/
theorem KernelBounds.action_joint (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) : Joint (Icc 0 U) (action ε F) :=
  (h.density_source hε hB hf).integral_joint ε

/-- Joint continuity of the integrating factor. -/
theorem KernelBounds.factor_joint (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) : Joint (Icc 0 U) (factor ε F) :=
  ContinuousOn.rexp ((h.action_joint hε hB hf).const_mul _)

/-- The factor solves the homogeneous equation with reversed damping. -/
theorem KernelBounds.factor_flow (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) :
    Flow ε T U (factor ε F)
      (fun t x v => factor ε F t x v * ((ε ^ 2)⁻¹ * rho F t x)) := by
  intro t ht y v
  exact (((h.density_source hε hB hf).integral_flow ε ht y v).const_mul ((ε ^ 2)⁻¹)).exp

/-- Integrated density is nonnegative when the gas is. -/
theorem action_nonneg (hp : ∀ s ∈ Icc 0 U, ∀ x v, 0 ≤ F s x v)
    {t : ℝ} (ht : t ∈ Icc 0 U) (ε : ℝ) (x v : Vel) :
    0 ≤ action ε F t x v := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact integral_nonneg (hp s (Icc_subset_Icc le_rfl ht.2 hs) _)

/-- The integrating factor dominates one on the nonnegative cone. -/
theorem factor_one (hp : ∀ s ∈ Icc 0 U, ∀ x v, 0 ≤ F s x v)
    {t : ℝ} (ht : t ∈ Icc 0 U) (ε : ℝ) (x v : Vel) :
    1 ≤ factor ε F t x v :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (action_nonneg hp ht ε x v))

/-- The integrating factor is increasing on a free flight for nonnegative gases. -/
theorem KernelBounds.factor_mono (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hp : ∀ s ∈ Icc 0 U, ∀ x v, 0 ≤ F s x v)
    {t : ℝ} (ht : t ∈ Icc 0 U) {s : ℝ} (hs : s ∈ Icc 0 t) (y v : Vel) :
    factor ε F s (freeX ε s y v) v ≤ factor ε F t (freeX ε t y v) v := by
  unfold factor
  rw [Real.exp_le_exp, action_line, action_line]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (((h.density_source hε hB hf).integrable ε y v).mono_set (Icc_subset_Icc le_rfl ht.2))
    ?_ (ae_of_all _ (Icc_subset_Icc le_rfl hs.2))) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact integral_nonneg (hp u (Icc_subset_Icc le_rfl ht.2 hu) _)

/-- Multiplying the attenuated pulse by the factor gives back the
compensated free pulse pointwise. -/
theorem pulse_mul_factor (ε T : ℝ) (H F : Gas) (t : ℝ) (x v : Vel) :
    pulse ε T H F t x v * factor ε F t x v = Real.exp (T / ε ^ 2) * H t x v := by
  rw [pulse, factor, mul_assoc, ← Real.exp_add, sub_add_cancel, mul_comm]

end BoltzmannBlowup.Fluid.Mild
