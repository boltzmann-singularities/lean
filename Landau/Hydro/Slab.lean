module

public import Landau.Hydro.Majorant
public import Landau.Hydro.Moments

/-!
# Velocity moments before the focus

Section 4.2 after (1.4) (`eq:hydro`). The factor `R⁻²` in B cancels
the velocity weight exactly. Retaining the translated algebraic profile
rather than just the exponential gives an explicit spatially uniform
bound for the density and all moments through order two on each closed
time interval ending before one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Landau.Hydro

/-- A common factor for the absolute bounds on a profile-controlled solution. -/
def amplitude (ε C : ℝ) : ℝ := (1 + |C| * ε) * ε

/-- The comparison amplitude is positive for a positive datum size. -/
theorem amplitude_pos {ε : ℝ} (hε : 0 < ε) (C : ℝ) : 0 < amplitude ε C := by
  unfold amplitude
  positivity

/-- Multiplication by the velocity weight cancels the algebraic tail of B. -/
theorem weighted_P (y v : Vel) :
    (1 + ‖v‖ ^ 2) * P y v =
      (1 / L (bracket v) ^ (3 / 4 : ℝ)) *
        Phi (D (bracket v) • y) * Real.exp (1 - bracket y) := by
  have hb := bracket_pos v
  have hL := L_pos hb.le
  rw [P, B, ← bracket_sq]
  field_simp

/-- Retain the logarithmic and algebraic localisations after applying the
moment weight, for later use away from the focus. -/
theorem weighted_le_sharp {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    (1 + ‖v‖ ^ 2) * |f t x v| ≤
      amplitude ε C / L (bracket v) ^ (3 / 4 : ℝ) *
        Phi (D (bracket v) • (x + (1 - t) • v)) := by
  have hL := L_pos (bracket_pos v).le
  have hA := amplitude_pos hε C
  let y := x + (1 - t) • v
  refine (mul_le_mul_of_nonneg_left (hf.abs_le_free hε ht x v) (by positivity :
    0 ≤ 1 + ‖v‖ ^ 2)).trans ?_
  calc
    _ = amplitude ε C * ((1 + ‖v‖ ^ 2) * P y v) := by
      unfold amplitude free y
      ring
    _ = amplitude ε C / L (bracket v) ^ (3 / 4 : ℝ) *
        Phi (D (bracket v) • y) * Real.exp (1 - bracket y) := by
      rw [weighted_P]
      ring
    _ ≤ _ := mul_le_of_le_one_right
      (mul_nonneg (div_nonneg hA.le (by positivity)) (Phi_pos _).le)
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket y)))

/-- The weight leaves a translated integrable function of the free coordinate. -/
theorem weighted_le {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    (1 + ‖v‖ ^ 2) * |f t x v| ≤ amplitude ε C * Phi (x + (1 - t) • v) := by
  have hA := amplitude_pos hε C
  have h := Real.one_le_rpow (one_le_L (bracket_pos v).le) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  exact (weighted_le_sharp hε hf ht x v).trans <| mul_le_mul
    (div_le_self hA.le h) (Phi_smul_le (one_le_D (one_le_bracket _)) _)
    (Phi_pos _).le hA.le

/-- The translated majorant is integrable at all times before focusing. -/
theorem integrable_translated_Phi {s : ℝ} (hs : 0 < s) (x : Vel) :
    Integrable (fun v : Vel => Phi (x + s • v)) :=
  (integrable_Phi.comp_add_left x).comp_smul hs.ne'

/-- Its integral reflects the three-dimensional Jacobian of free transport. -/
theorem integral_translated_Phi {s : ℝ} (hs : 0 < s) (x : Vel) :
    (∫ v : Vel, Phi (x + s • v)) = (s ^ 3)⁻¹ * ∫ y, Phi y := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun v : Vel => Phi (x + v)) s
    (hR := hs.le)
  simpa only [show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul, integral_add_left_eq_self] using h

/-- Absolute convergence of the three raw moments at each pre-focal point. -/
theorem finite_moments {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x : Vel} (hm : Measurable (f t x)) :
    FiniteVelocityMoments (f t x) :=
  FiniteVelocityMoments.of_majorant hm
    ((integrable_translated_Phi (sub_pos.mpr ht.2) x).const_mul (amplitude ε C))
    (.of_forall fun v => weighted_le hε hf ht x v)

/-- All absolute moments through order two have a common bound, uniform in
space and time up to each T strictly less than one. -/
theorem slab_bound {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    (hm : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, Measurable (f t x))
    {T : ℝ} (hT : T < 1) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vel) :
    Integrable (fun v => (1 + ‖v‖ ^ 2) * |f t x v|) ∧
    (∫ v, (1 + ‖v‖ ^ 2) * |f t x v|) ≤
      amplitude ε C * ((1 - T) ^ 3)⁻¹ * ∫ y, Phi y := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT⟩
  have hst := sub_pos.mpr ht'.2
  have h := (integrable_translated_Phi hst x).const_mul (amplitude ε C)
  have hi : Integrable (fun v => (1 + ‖v‖ ^ 2) * |f t x v|) := by
    have hm' := hm t ht' x
    refine h.mono' (by fun_prop) (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact weighted_le hε hf ht' x v
  refine ⟨hi, (integral_mono hi h (fun v => weighted_le hε hf ht' x v)).trans ?_⟩
  rw [integral_const_mul, integral_translated_Phi hst, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos (sub_pos.mpr hT) 3)
      (pow_le_pow_left₀ (sub_pos.mpr hT).le (sub_le_sub_left ht.2 _) 3))
    (amplitude_pos hε C).le) (integral_nonneg fun _ => (Phi_pos _).le)

end Landau.Hydro
