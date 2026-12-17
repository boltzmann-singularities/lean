module

public import Boltzmann.Geometry.CutoffLine

/-!
# A spatial pair estimate on the time slab

Section 5 (`sec:limit`), the symmetric weak form of `eq:boltz`.
Translate x by (1−t)v before integrating in time. This gives a free line
of speed |v−w| for the second spatial tail. The resulting bound
`pairSpatial_bound` holds over the full x space, so no compact support
restriction on x is needed.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped ENNReal

/-- Integral of the two spatial tails in x and t. -/
def pairSpatial (b : ℝ) (v w : Vel) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 2, ∫⁻ x, ENNReal.ofReal (H t x v ^ (-b) * H t x w ^ (-b))

/-- Translation in x straightens one of the two free lines. -/
theorem pairSpatial_eq (b : ℝ) (v w : Vel) :
    pairSpatial b v w = ∫⁻ y : Vel, ENNReal.ofReal (bracket y ^ (-b)) *
      ∫⁻ t in Icc (0 : ℝ) 2, ENNReal.ofReal (lineKernel b y (w - v) t) := by
  have hm : Measurable (fun a : Vel × ℝ => ENNReal.ofReal (bracket a.1 ^ (-b)) *
      ENNReal.ofReal (lineKernel b a.1 (w - v) a.2)) := by
    unfold lineKernel bracket
    fun_prop
  have hs := lintegral_lintegral_swap
    (μ := (volume : Measure Vel)) (ν := volume.restrict (Icc (0 : ℝ) 2))
    (f := fun y t => ENNReal.ofReal (bracket y ^ (-b)) *
      ENNReal.ofReal (lineKernel b y (w - v) t)) hm.aemeasurable

  refine Eq.trans ?_ (hs.symm.trans (lintegral_congr fun _ =>
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
  refine lintegral_congr fun t => ?_
  rw [← lintegral_add_left_eq_self _ (-((1 - t) • v))]
  refine lintegral_congr fun y => ?_
  have he (z : Vel) : H t (-(1 - t) • v + y) z =
      bracket (y + (1 - t) • (z - v)) := by
    unfold H Y
    congr 1
    module
  rw [← neg_smul, he w, he v, sub_self, smul_zero, add_zero,
    ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos _).le _)]
  rfl

/-- A line with any speed gains the inverse of one plus that speed. -/
theorem slab_line_decay {b : ℝ} (hb : 1 < b) (y h : Vel) :
    (∫⁻ t in Icc (0 : ℝ) 2, ENNReal.ofReal (lineKernel b y h t)) ≤
      ENNReal.ofReal ((2 + lineMass b) * (2 / (1 + ‖h‖))) := by
  have hc := lineControl_slab hb (V := 1 + ‖h‖) (by positivity)
  have hρ : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hm := lineMass_nonneg b
  rcases le_total ‖h‖ 1 with hh|hh
  · have hu := hc.uniform 1 hρ y h
    rw [lineIntegral, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hu
    refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (by positivity)).mpr (by linarith))
  · have hd := hc.decay 1 hρ y h (by linarith)
    simpa only [lineIntegral, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_one] using hd


/-- Constant in the spatial pair estimate. -/
def pairSpatialCoeff (b : ℝ) : ℝ := (2 + lineMass b) * 2 * tailMass b

/-- The spatial pair coefficient is nonnegative. -/
theorem pairSpatialCoeff_nonneg (b : ℝ) : 0 ≤ pairSpatialCoeff b := by
  have hm := lineMass_nonneg b
  have ht := tailMass_nonneg b
  unfold pairSpatialCoeff
  positivity

/-- The spatial tails together buy one inverse power of relative speed. -/
theorem pairSpatial_bound {b : ℝ} (hb : 3 < b) (v w : Vel) :
    pairSpatial b v w ≤ ENNReal.ofReal (pairSpatialCoeff b / (1 + ‖v - w‖)) := by
  have hm := lineMass_nonneg b
  rw [pairSpatial_eq]
  apply le_trans (lintegral_mono fun y => mul_le_mul_right
    (slab_line_decay (by linarith : 1 < b) y (w - v)) (ENNReal.ofReal (bracket y ^ (-b))))
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_bracket_rpow_neg hb) (Eventually.of_forall fun z =>
      Real.rpow_nonneg (bracket_pos z).le _)]
  have ht := tailMass_nonneg b
  rw [← tailMass, ← ENNReal.ofReal_mul ht, pairSpatialCoeff, norm_sub_rev]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

end Boltzmann.Geometry
