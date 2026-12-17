module

public import Landau.Data.Localisation
public import Landau.Data.Radial
public import Landau.Data.Shear
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Phase-space majorants for the Landau datum

Sections 1 and 4.1, (1.2) (`eq:data`) and (1.3) (`eq:profile`).
The factor D⁻³ from the rescaled spatial integral allows both the
energy estimate and the squared second derivative estimate at their
logarithmic endpoints. The exponential absorbs arbitrary powers of the
moving spatial bracket. The main results are `integrable_moving_weight`,
`integrable_moments_P`, `integrable_sq_PD2` and
`initial_moments_integrable`. The Fubini argument follows
`BoltzmannBlowup.Data.Moments` (focusing, 7d12bcb).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace Landau

/-- Spatial scaling by the velocity-dependent reciprocal width costs D⁻³. -/
theorem integrable_scaled_Phi {F : Vel → ℝ}
    (hm : Measurable F) (hn : ∀ v, 0 ≤ F v)
    (hi : Integrable (fun v => F v * D (bracket v) ^ (-3 : ℤ))) :
    Integrable (fun z : Phase => F z.2 * Phi (D (bracket z.2) • z.1)) (volume.prod volume) := by
  have hD (v : Vel) := D_pos (bracket_pos v)
  have hmeas : Measurable (fun z : Phase => F z.2 * Phi (D (bracket z.2) • z.1)) := by
    unfold Phi D L bracket
    fun_prop
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine Eventually.of_forall fun v => ?_
    exact ((integrable_comp_smul_iff volume Phi (hD v).ne').2 integrable_Phi).const_mul (F v)
  · have he (v : Vel) : (∫ y : Vel, ‖F v * Phi (D (bracket v) • y)‖) =
        F v * D (bracket v) ^ (-3 : ℤ) * ∫ y, Phi y := by
      have hpos (y : Vel) : 0 ≤ F v * Phi (D (bracket v) • y) :=
        mul_nonneg (hn v) (Phi_pos _).le
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
      rw [integral_const_mul, Measure.integral_comp_smul volume Phi,
        show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (hD v).le _)),
        show D (bracket v) ^ (-3 : ℤ) = (D (bracket v) ^ 3)⁻¹ by norm_num, mul_assoc]
    exact (hi.mul_const (∫ y, Phi y)).congr (Eventually.of_forall fun v => (he v).symm)

/-- Exponential localisation absorbs every fixed polynomial in the spatial bracket. -/
theorem bracket_pow_mul_exp_le (k : ℕ) (y : Vel) :
    bracket y ^ k * Real.exp (1 - bracket y) ≤ Real.exp 1 * k.factorial := by
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp (bracket y) (bracket_pos y).le k)
  rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le).trans_eq (by ring)

/-- All polynomial moments in y, weighted by mass plus kinetic energy,
are integrable in the moving coordinates. -/
theorem integrable_moving_weight (k : ℕ) :
    Integrable (fun z : Phase => bracket z.2 ^ 2 * bracket z.1 ^ k * P z.1 z.2)
      (volume.prod volume) := by
  let F := fun v : Vel => bracket v ^ 2 * B (bracket v)
  have hm : Measurable F := by unfold F B L bracket; fun_prop
  have hn (v : Vel) : 0 ≤ F v := mul_nonneg (sq_nonneg _) (B_pos (bracket_pos v)).le
  have hi := (integrable_scaled_Phi hm hn integrable_energy_weight).const_mul
    (Real.exp 1 * k.factorial)
  have hc : Continuous (fun z : Phase => bracket z.2 ^ 2 * bracket z.1 ^ k * P z.1 z.2) :=
    (((continuous_bracket.comp continuous_snd).pow 2).mul
      ((continuous_bracket.comp continuous_fst).pow k)).mul continuous_P
  refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hp := P_pos z.1 z.2
  have hb := bracket_pos z.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_trans (le_of_eq (show _ = bracket z.1 ^ k * Real.exp (1 - bracket z.1) *
      (F z.2 * Phi (D (bracket z.2) • z.1)) by unfold P F; ring))
    (mul_le_mul_of_nonneg_right (bracket_pow_mul_exp_le k z.1)
      (mul_nonneg (hn z.2) (Phi_pos _).le))

/-- The moving majorants remain integrable after any free shear. -/
theorem integrable_sheared_weight (k : ℕ) (s : ℝ) :
    Integrable (fun z : Phase => bracket z.2 ^ 2 * bracket (z.1 + s • z.2) ^ k *
      P (z.1 + s • z.2) z.2) (volume.prod volume) :=
  (measurePreserving_flight_shear s).integrable_comp_of_integrable (integrable_moving_weight k)

/-- Control of the physical quadratic moment by the moving quadratic majorant. -/
theorem moment_le_shear (s : ℝ) (x v : Vel) :
    bracket v ^ 2 + ‖x‖ ^ 2 ≤
      (3 + 2 * s ^ 2) * (bracket v ^ 2 * bracket (x + s • v) ^ 2) := by
  have hx : ‖x‖ ≤ ‖x + s • v‖ + |s| * ‖v‖ := by
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] using
      norm_sub_le (x + s • v) (s • v)
  have hk := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hz := sq_nonneg (‖x + s • v‖ - |s| * ‖v‖)
  have h : ‖x‖ ^ 2 ≤ 2 * ‖x + s • v‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2 := by
    nlinarith only [hk, hz, congrArg (fun a : ℝ => a * ‖v‖ ^ 2) (sq_abs s)]
  rw [bracket_sq, bracket_sq]
  linarith only [h, show (0 : ℝ) ≤
    2 + 2 * ‖v‖ ^ 2 + ‖x + s • v‖ ^ 2 + 3 * ‖v‖ ^ 2 * ‖x + s • v‖ ^ 2 +
    2 * s ^ 2 * (1 + ‖x + s • v‖ ^ 2 + ‖v‖ ^ 2 * ‖x + s • v‖ ^ 2) by positivity]

/-- The free envelope controls both second moments on any fixed time slice. -/
theorem integrable_moments_P (s : ℝ) :
    Integrable (fun z : Phase => (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * P (z.1 + s • z.2) z.2)
      (volume.prod volume) := by
  have hi := (integrable_sheared_weight 2 s).const_mul (3 + 2 * s ^ 2)
  have hm : Measurable (fun z : Phase =>
      (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * P (z.1 + s • z.2) z.2) := by
    unfold P B D L Phi bracket
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hp := P_pos (z.1 + s • z.2) z.2
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (moment_le_shear s z.1 z.2) hp.le

/-- Theorem 1, finite mass, energy and spatial second moment of (1.2). -/
theorem initial_moments_integrable (ε : ℝ) :
    Integrable (fun z : Phase => (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * datum ε z.1 z.2)
      (volume.prod volume) := by
  refine ((integrable_moments_P 1).const_mul ε).congr (Eventually.of_forall fun z => ?_)
  simp only [one_smul, datum, mul_left_comm ε]

/-- Pointwise bound by the velocity weight of the Sobolev integral times a
single localisation. -/
theorem sq_PD2_le (y v : Vel) :
    (P y v * D (bracket v) ^ 2) ^ 2 ≤
      (B (bracket v) * D (bracket v) ^ 2) ^ 2 * Phi (D (bracket v) • y) := by
  let X := Phi (D (bracket v) • y)
  have hx : 0 < X := Phi_pos _
  have hx1 : X ≤ 1 := Phi_le_one _
  have he : Real.exp (1 - bracket y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket y))
  have hb : P y v ≤ B (bracket v) * X :=
    mul_le_of_le_one_right (mul_pos (B_pos (bracket_pos v)) hx).le he
  refine (pow_le_pow_left₀ (mul_nonneg (P_pos y v).le (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) 2).trans ?_
  rw [mul_right_comm (B (bracket v)), mul_pow]
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hx.le hx1)
    (sq_nonneg _)

/-- The squared second derivative majorant on every freely sheared slice. -/
theorem integrable_sq_PD2 (s : ℝ) :
    Integrable (fun z : Phase => (P (z.1 + s • z.2) z.2 * D (bracket z.2) ^ 2) ^ 2)
      (volume.prod volume) := by
  suffices hi : Integrable (fun z : Phase => (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2)
      (volume.prod volume) from
    (measurePreserving_flight_shear s).integrable_comp_of_integrable hi
  let F := fun v : Vel => (B (bracket v) * D (bracket v) ^ 2) ^ 2
  have hm : Measurable F := by unfold F B D L bracket; fun_prop
  have hF : Integrable (fun v => F v * D (bracket v) ^ (-3 : ℤ)) := by
    refine integrable_sobolev_weight.congr (Eventually.of_forall fun v => ?_)
    have hd := D_pos (bracket_pos v)
    change _ = F v * D (bracket v) ^ (-3 : ℤ)
    rw [show D (bracket v) ^ (-3 : ℤ) = (D (bracket v) ^ 3)⁻¹ by norm_num]
    unfold F
    field_simp
  have hi := integrable_scaled_Phi hm (fun _ => sq_nonneg _) hF
  have hh : Measurable (fun z : Phase => (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2) := by
    unfold P B D Phi L bracket
    fun_prop
  refine hi.mono' hh.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_PD2_le _ _

end Landau
