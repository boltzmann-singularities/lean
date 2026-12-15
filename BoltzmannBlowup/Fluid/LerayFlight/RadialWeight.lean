module

public import BoltzmannBlowup.Fluid.LerayFlight.Observation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The cost of a spherical observation

The reciprocal squared radius cancels exactly the area growth
of a three-dimensional shell. This cancellation keeps the acoustic
test energy bounded under every outward translation of the radial
profile for Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Metric Energy

variable {a b c L M k : ℝ} {g : ℝ → ℝ}

/-- The support annulus centred at y. -/
def band (y : Vel) (a b : ℝ) := {x : Vel | ‖x-y‖ ∈ Icc a b}

/-- Measurability of a translated shell. -/
theorem band_measurable (y : Vel) (a b : ℝ) : MeasurableSet (band y a b) :=
  (show Measurable (fun x : Vel => ‖x-y‖) by fun_prop) measurableSet_Icc

/-- Majorant for the square of a radial wave component. -/
def radialWeight (y : Vel) (a b : ℝ) (x : Vel) :=
  (Icc a b).indicator (fun r => (r^2)⁻¹) ‖x-y‖

/-- Area of the unit sphere in terms of the volume of the unit ball. -/
def area := 3 * volume.real (ball (0 : Vel) 1)

/-- Positivity is not needed in the radial integration formula. -/
theorem area_nonneg : 0 ≤ area := mul_nonneg (by norm_num) measureReal_nonneg

/-- The majorant has mass proportional to the width of the shell.
This holds for every centre and every positive inner radius. -/
theorem radial_weight (ha : 0 < a) (hb : a ≤ b) (y : Vel) :
    Integrable (radialWeight y a b) ∧ (∫ x, radialWeight y a b x) = area * (b-a) := by
  let F := (Icc a b).indicator (fun r => (r^2)⁻¹)
  have he : EqOn (fun r => r^2 * F r) ((Icc a b).indicator (fun _ => 1)) (Ioi 0) := by
    intro r hr
    change r^2 * F r = _
    by_cases hs : r ∈ Icc a b
    · rw [show F r = (r^2)⁻¹ from indicator_of_mem hs _, indicator_of_mem hs,
        mul_inv_cancel₀ (pow_ne_zero _ (mem_Ioi.mp hr).ne')]
    simp only [F,indicator_of_notMem hs,mul_zero]
  have hh : Icc a b ⊆ Ioi 0 := fun _ hr => ha.trans_le hr.1
  have hi : Integrable (fun x : Vel => F ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Vel),show Module.finrank ℝ Vel = 3 by
      simp [Vel]]
    simp only [show 3-1 = (2:ℕ) from rfl,smul_eq_mul]
    rw [integrableOn_congr_fun he measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet,
      inter_eq_self_of_subset_left hh]
    exact integrable_const _
  refine ⟨hi.comp_sub_right y, (integral_sub_right_eq_self (fun x : Vel => F ‖x‖) y).trans ?_⟩
  rw [integral_fun_norm_addHaar (volume : Measure Vel) F,
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  simp only [show 3-1 = (2:ℕ) from rfl,smul_eq_mul,nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right hh,setIntegral_const,Real.volume_real_Icc_of_le hb,
    smul_eq_mul,mul_one,area]
  push_cast
  ring

/-- Uniform radial coefficient depending only on a fixed lower bound for
the inner radius and the signed sound speed. -/
def factor (c k : ℝ) := |k⁻¹| + 1 + c⁻¹

/-- Cost for tests supported on shells of width at most L. -/
def waveCost (c L k : ℝ) := 1 + factor c k ^ 2 * (area * L)

/-- The added constant makes the bound strictly positive. -/
theorem waveCost_pos (hL : 0 ≤ L) (c k : ℝ) : 0 < waveCost c L k :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (mul_nonneg area_nonneg hL))

/-- For a test decaying like the inverse radius, the common square
bound depends on width and coefficient alone. -/
theorem wave_bound {ψ : Potential} {y : Vel} (hψ : Good ψ)
    (ha : 0 < a) (hb : a ≤ b) (hL : b-a ≤ L)
    (hzero : ∀ x ∉ band y a b, ψ x = 0)
    (hdecay : ∀ x ∈ band y a b, |ψ x| * ‖x-y‖ ≤ factor c k * M) :
    SquareBound volume ψ (waveCost c L k * M^2) := by
  obtain ⟨hi,he⟩ := radial_weight ha hb y
  refine hψ.sq.widen ((integral_mono hψ.sq.int (hi.const_mul ((factor c k*M)^2))
    (fun x => ?_)).trans ?_)
  · by_cases hx : x ∈ band y a b
    · have hxx : ‖x-y‖ ∈ Icc a b := hx
      have hn := ha.trans_le hxx.1
      have hp := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hdecay x hx) 2
      rw [mul_pow,sq_abs] at hp
      rw [radialWeight,indicator_of_mem hxx,← div_eq_mul_inv,le_div_iff₀ (pow_pos hn 2)]
      exact hp
    have hxx : ‖x-y‖ ∉ Icc a b := hx
    simp only [hzero x hx,radialWeight,indicator_of_notMem hxx,mul_zero]
    norm_num
  · rw [integral_const_mul,he]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL area_nonneg)
      (sq_nonneg _)).trans ?_
    unfold waveCost
    linarith only [sq_nonneg M]


end BoltzmannBlowup.Fluid.LerayFlight
