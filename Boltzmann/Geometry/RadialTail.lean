module

public import Boltzmann.Geometry.AngularMajorant
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A radial tail with uniform mass

Section 3, `eq:large`. The velocity-drop region has r ≥ V/2. Extending
this region slightly to r > V/4 gives an upper bound whose integral is
independent of V when the degree is strictly negative.

Equation (3.3) (`eq:large`). See `Geometry.radialMass_pos` and `Geometry.radialTail_integral`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped ENNReal

/-- Geometrically decaying radial tail in the exchanged variables. -/
def radialTail (d V r : ℝ) : ℝ≥0∞ :=
  if V / 4 < r then ENNReal.ofReal ((r / V) ^ d / r) else 0

/-- The mass of the tail, independent of V. -/
def radialMass (d : ℝ) : ℝ := (4 : ℝ) ^ (-d) / (-d)

/-- Measurability of the radial majorant. -/
theorem measurable_radialTail (d V : ℝ) : Measurable (radialTail d V) := by
  unfold radialTail
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

/-- The radial mass is positive when the tail decays. -/
theorem radialMass_pos {d : ℝ} (hd : d < 0) : 0 < radialMass d :=
  div_pos (by positivity) (neg_pos.mpr hd)

/-- Integrate the radial tail, retaining the exact constant. -/
theorem radialTail_integral {d V : ℝ} (hd : d < 0) (hV : 0 < V) :
    (∫⁻ r in Ioi (0 : ℝ), radialTail d V r) = ENNReal.ofReal (radialMass d) := by
  let f (r : ℝ) := ENNReal.ofReal ((r / V) ^ d / r)
  have he : radialTail d V = (Ioi (V / 4)).indicator f := by
    ext r
    simp only [radialTail, f, indicator, mem_Ioi]
  have hv : 0 < V / 4 := by positivity
  have hd' : d - 1 < -1 := by linarith
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (V / 4))] fun r : ℝ => r ^ (d - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (hv.trans hr).le _
  have hi := (ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt hd' hv) hn).symm

  rw [he, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hv.le)]
  calc
    _ = ∫⁻ r in Ioi (V / 4), ENNReal.ofReal (V ^ (-d)) * ENNReal.ofReal (r ^ (d - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr' : 0 < r := hv.trans hr
      unfold f
      rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow hr'.le hV.le,
        Real.rpow_sub_one hr'.ne', Real.rpow_neg hV.le]
      congr 1
      ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hi, integral_Ioi_rpow_of_lt hd' hv,
        sub_add_cancel, ← ENNReal.ofReal_mul (by positivity), radialMass, Real.rpow_neg hV.le,
        Real.div_rpow hV.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      field_simp

end Boltzmann.Geometry
