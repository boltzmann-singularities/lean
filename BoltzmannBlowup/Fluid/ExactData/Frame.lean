module

public import BoltzmannBlowup.Fluid.ExactData.Window

/-!
# Parameters of the completed Gaussian

For the Maxwellian in §2 (`sec:regular`) the localised increments
are smooth and compactly supported in the base variables. The completed
square has a smooth positive amplitude, a bounded centre and a
dilation which differs from one only on a compact set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open Function

/-- Regularity of the temperature and velocity increments after localisation. -/
structure Frame (q : Base → ℝ) (w : Base → Vel) : Prop where
  /-- Smooth temperature increment. -/
  heat : ContDiff ℝ ∞ q
  /-- Smooth velocity. -/
  speed : ContDiff ℝ ∞ w
  /-- Temperature interval. -/
  small : ∀ p, |q p| ≤ 1/2
  /-- Compact support of the increment. -/
  heat_compact : HasCompactSupport q
  /-- Compact support of the velocity. -/
  speed_compact : HasCompactSupport w

variable {r : ℝ} {u : Vel → Vel} {ψ : Vel → ℝ} {χ : Base → ℝ}
  {q : Base → ℝ} {w : Base → Vel}

/-- Restrict the initial hydrostatic parameters to the chosen cutoff. -/
theorem Window.frame (h : Window u ψ r χ) (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ ψ) :
    Frame (offset χ ψ) (drift χ u) := by
  have hc := h.smooth
  refine ⟨?_,?_,h.small,?_,?_⟩
  · unfold offset
    fun_prop
  · unfold drift
    fun_prop
  · exact h.compact.mul_right (f' := fun p => p.1 * (p.2.1 * ψ p.2.2))
  · refine HasCompactSupport.of_support_subset_isCompact h.compact.isCompact ?_
    intro p hp'
    apply subset_closure
    exact Function.mem_support.mpr fun hzero => hp' (by simp [drift,hzero])

namespace Frame

/-- The absolute temperature stays positive. -/
theorem plus (h : Frame q w) (p : Base) : 0 < 1+q p := by
  linarith only [(thermal_range (h.small p)).1]

/-- The mass density stays positive. -/
theorem minus (h : Frame q w) (p : Base) : 0 < 1-q p := by
  linarith only [(thermal_range (h.small p)).2.2.1]

/-- Smooth dilation in the velocity argument. -/
theorem dilation_smooth (h : Frame q w) : ContDiff ℝ ∞ (fun p => dilation (q p)) := by
  have hh : ContDiff ℝ ∞ (fun p => (1-q p)/(1+q p)) :=
    (contDiff_const.sub h.heat).div (contDiff_const.add h.heat) (fun p => (h.plus p).ne')
  exact hh.sqrt fun p => (div_pos (h.minus p) (h.plus p)).ne'

/-- The deviation of the dilation from one is compactly supported. -/
theorem dilation_compact (h : Frame q w) :
    HasCompactSupport (fun p => dilation (q p) - 1) :=
  h.heat_compact.comp_left (g := fun s => dilation s - 1) (by simp [dilation])

/-- Dilation is a temperate multiplier. -/
theorem dilation_growth (h : Frame q w) :
    HasTemperateGrowth (fun p => dilation (q p)) := by
  have hh := h.dilation_compact.hasTemperateGrowth (h.dilation_smooth.sub contDiff_const)
  have he : (fun p => dilation (q p)) = (fun p => dilation (q p) - 1) + (fun _ => 1) := by
    ext p
    simp
  rw [he]
  exact hh.add (HasTemperateGrowth.const _)

/-- Smooth centre of the completed Gaussian. -/
theorem centre_smooth (h : Frame q w) :
    ContDiff ℝ ∞ (fun p => centre (q p) (w p)) := by
  have ht : ContDiff ℝ ∞ (fun p => 2/(1-q p)) :=
    contDiff_const.div (contDiff_const.sub h.heat) (fun p => (h.minus p).ne')
  exact ht.smul h.speed

/-- Compact support of the centre. -/
theorem centre_compact (h : Frame q w) :
    HasCompactSupport (fun p => centre (q p) (w p)) :=
  h.speed_compact.smul_left (f := fun p => 2/(1-q p))

/-- Smooth scalar coefficient after completion of the square. -/
theorem height_smooth (h : Frame q w) :
    ContDiff ℝ ∞ (fun p => height (q p) (w p)) := by
  have hr : ContDiff ℝ ∞ (fun p => (1+q p)^(-(3:ℝ)/2)) :=
    (contDiff_const.add h.heat).rpow contDiff_const (fun p => (h.plus p).ne')
  have he : ContDiff ℝ ∞ (fun p => ‖w p‖^2 / (2*(1-q p))) :=
    (h.speed.norm_sq ℝ).div (contDiff_const.mul (contDiff_const.sub h.heat))
      (fun p => (mul_pos zero_lt_two (h.minus p)).ne')
  exact ((contDiff_const.sub h.heat).mul hr).mul he.exp

end Frame


end BoltzmannBlowup.Fluid.Thermal.ExactData
