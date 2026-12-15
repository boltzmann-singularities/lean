module

public import BoltzmannBlowup.Fluid.GaussianPulse.Transport
public import BoltzmannBlowup.Fluid.Pulse.Partition

/-!
# The printed series in physical coordinates

Section 3, (3.4) (`eq:pulse`). The even extension used for the smooth
phase estimates agrees, on nonnegative arguments, with a test function
compactly supported in (1/2,4). Move the common Gaussian outside the
sum and write both packet coordinates in terms of the spatial radius.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

/-- A cutoff with the required support on the real line. -/
def radialCutoff (s : ℝ) : ℝ := Real.smoothTransition (2*s) * ζ s

/-- Only nonnegative arguments occur in the pulse. -/
theorem radialCutoff_eq {s : ℝ} (hs : 0 ≤ s) : radialCutoff s = ζ s := by
  by_cases h : ζ s = 0
  · simp [radialCutoff,h]
  have hl := (ζ_range hs h).1
  rw [radialCutoff,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

/-- All the requirements on the scalar function in (3.4). -/
theorem radialCutoff_properties :
    ContDiff ℝ ∞ radialCutoff ∧ HasCompactSupport radialCutoff ∧
    tsupport radialCutoff ⊆ Ioo ((1:ℝ)/2) 4 ∧ (∀ s, 0 ≤ radialCutoff s) ∧
    ∀ s ∈ Icc (1:ℝ) 3, radialCutoff s = 1 := by
  have hlo : tsupport radialCutoff ⊆ Icc ((2:ℝ)/3) (7/2) := by
    refine closure_minimal ?_ isClosed_Icc
    intro s hs
    have he : radialCutoff s ≠ 0 := hs
    have hp : 0 ≤ s := by
      by_contra! hn
      exact he (by rw [radialCutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
    rw [radialCutoff_eq hp] at he
    exact Ioo_subset_Icc_self (ζ_range hp he)
  refine ⟨(Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => 2*s) by fun_prop)).mul ζ_smooth,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hlo,?_,
    fun s => mul_nonneg (Real.smoothTransition.nonneg _) (ζ_nonneg s),?_⟩
  · intro s hs
    obtain ⟨hl,hu⟩ := hlo hs
    exact ⟨by linarith,by linarith⟩
  · intro s hs
    exact (radialCutoff_eq (zero_le_one.trans hs.1)).trans (ζ_one hs.1 hs.2)

/-- The prescribed powers of the dyadic radius. -/
theorem scales (n : ℕ) :
    radius n = ((2:ℝ)^n)⁻¹ ∧ speed n = radius n ^ (-(1:ℝ)/64) ∧
    axialScale n = radius n ^ (-(1:ℝ)/12) := by
  rw [← sc_one,← radius_inv,inv_inv]
  simp only [speed,axialScale,radius,sc_rpow,speedPower,β]
  norm_num

/-- The positive correction with the real-line cutoff and coefficient
expressed in terms of the spatial radius. -/
theorem correction_formula (d : ℝ) (n : ℕ) (y z : Vel) :
    correction d n (y,z) =
      radius n ^ d * (speed n ^ 3)⁻¹ * radialCutoff (‖z‖ / speed n) * shape n y z := by
  rw [radialCutoff_eq (div_nonneg (norm_nonneg _) (speed_pos n).le)]
  simp only [correction,radius,sc_rpow,neg_one_mul]

/-- The original Gaussian is common to every summand, including at the focus. -/
theorem series_formula (ε T : ℝ) (P : Packets) (d : ℝ) (N : ℕ) (t : ℝ) (x v : Vel) :
    series ε T P d N t x v = Real.exp (-‖Y ε T t x v‖^2) * ∑' j : ℕ,
      let n := N+j
      let p := ((radius n)⁻¹ • Y ε T t x v, (radius n / ε) • v)
      (radius n / ε)^3 * ((P.P n).A (speed n) p + correction d n p) := by
  rw [series,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [shell,profile,signedPart,positivePart,gaussian_chart,radius_inv]
  rw [← mul_add,mul_left_comm]
  rfl

end BoltzmannBlowup.Fluid.GaussianPulse
