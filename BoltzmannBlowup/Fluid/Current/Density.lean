module

public import BoltzmannBlowup.Fluid.Current.Defect
public import BoltzmannBlowup.Fluid.Gain.Weights

/-!
# Gradient of the density error

Section 6 (`eq:rho`). The improved narrow exponent gives exactly the
time power 1/16 in the density estimate. The polynomially decaying
part is integrable uniformly in time. Theorem `density_estimate`
applies this to the compensated difference.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Gain Perturb

variable {ε T C : ℝ}

private theorem error_profile_bound (hε : 0 < ε) (hT : 0 < T) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ x,
      IntegralBound volume (narrow ε T order t x) (D * timeScale T t ^ (-(1 : ℝ) / 16)) := by
  obtain ⟨D, hD, hd⟩ := narrow_mass hε hT.le
    (show transportB ≤ order by norm_num [order, decayQ, transportB])
    (by norm_num [order, decayQ, transportB])
  refine ⟨D, hD, fun t ht x => ?_⟩
  have hs := timeScale_pos ht.2.ne
  refine (hd t ⟨ht.1, ht.2.le.trans (le_add_of_nonneg_right zero_le_one)⟩
    ht.2.ne x).enlarge ?_
  rw [show -(3 - order) / (1 + transportB) = -(1 : ℝ) / 16 by
    norm_num [order, transportB, decayQ]]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hD.le (decay_le_one transportB_pos.le _)) (by positivity)

/-- The moment of every controlled error has at most the singularity in (6.2). -/
theorem density_control (hε : 0 < ε) (hT : 0 < T) (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ f, Control ε T t f C → ∀ x,
      |∫ v, f x v| ≤ D * timeScale T t ^ (-(1 : ℝ) / 16) := by
  obtain ⟨A, hA, ha⟩ := error_profile_bound hε hT
  obtain ⟨B, hB, hb⟩ := polynomial_mass (show 3 < (7 : ℝ) / 2 by norm_num)
  refine ⟨C * B + C * A, by positivity, fun t ht f hf x => ?_⟩
  obtain ⟨g, hg, he, hp⟩ := hf
  have hd : IntegralBound volume (g x) (C * B) :=
    hb.dom hC.le (fun v => by simpa only [tail, neg_div] using he x v)
  have hi : IntegralBound volume (f x)
      (C * B + C * (A * timeScale T t ^ (-(1 : ℝ) / 16))) :=
    hd.add_of_le ((ha t ht x).const_mul hC.le) (Moments.slice_meas hg.measurable x)
      (fun v => (hp x v).trans (add_le_add le_rfl (le_abs_self _)))
  refine hi.abs_le.trans ?_
  have hk : 1 ≤ timeScale T t ^ (-(1 : ℝ) / 16) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (timeScale_pos ht.2.ne)
      (min_le_left _ _) (by norm_num)
  rw [add_mul, mul_assoc C A]
  exact add_le_add (le_mul_of_one_le_right (by positivity) hk) le_rfl

/-- The spatial gradient of the difference in densities has the explicit
weak time singularity of `eq:rho`. -/
theorem density_estimate {F H : Gas} (hε : 0 < ε) (hT : 0 < T)
    (hf : ∀ t ∈ Ico 0 T, Slice F t) (hh : ∀ t ∈ Ico 0 T, Slice H t)
    (hC : 0 < C) (hd : ∀ i t, t ∈ Ico 0 T → Control ε T t (defect ε T H F i t) C) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ x i,
      |fderiv ℝ (rho F t - leading ε T t • rho H t) x (axis i)| ≤
        D * timeScale T t ^ (-(1 : ℝ) / 16) := by
  obtain ⟨D, hD, he⟩ := density_control hε hT hC
  refine ⟨D, hD, fun t ht x i => ?_⟩
  rw [rho_defect (hf t ht) (hh t ht)]
  exact he t ht _ (hd i t ht) x

end BoltzmannBlowup.Fluid.Current
