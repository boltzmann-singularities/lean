module

public import BoltzmannBlowup.Fluid.CostBound.Cap
public import BoltzmannBlowup.Fluid.Global.Continuous

/-!
# Comparing the trajectory cost to the truncated gain and mass

Remark 4 after `sec:conclude`. On velocity slices of bounded
entropy, the comparison only needs accurate approximations of the
two gains and the two scalar collision frequencies. This estimate
keeps the dependence on the mass and the velocity cutoff explicit.
The main declaration is `compare`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Global.CostBound

open GainCompact

variable {f g F G : Vel → ℝ} {a b L δ : ℝ}

/-- The second alternative in the definition of the cost. -/
theorem cost_gain (V a b : ℝ) (hf : Integrable f) (hg : Integrable g)
    (nf : ∀ v, 0 ≤ f v) (ng : ∀ v, 0 ≤ g v) :
    costBall V a b f g ≤ (∫ v, |cappedGain a f v - cappedGain b g v|) +
      size V * |frequency a f - frequency b g| := by
  have hi : Integrable (fun v => |cappedGain a f v - cappedGain b g v|) :=
    ((cappedGain_int a hf).sub (cappedGain_int b hg)).abs
  have hj : IntegrableOn (fun _ => |frequency a f - frequency b g|)
      (closedBall (0 : Vel) V) := integrableOn_const measure_closedBall_lt_top.ne
  have hk := hi.integrableOn (s := closedBall (0 : Vel) V)
  refine (integral_mono_of_nonneg (ae_of_all _ (cost_nonneg nf ng a b))
    (hk.add hj) (ae_of_all _ fun _ => min_le_right _ _)).trans ?_
  rw [integral_add' hk hj, setIntegral_const, smul_eq_mul]
  exact add_le_add (setIntegral_le_integral hi (ae_of_all _ fun _ => abs_nonneg _)) le_rfl

private theorem chain (hf : Integrable f) (hg : Integrable g) (hF : Integrable F) :
    (∫ v, |f v - g v|) ≤ (∫ v, |f v - F v|) + ∫ v, |F v - g v| := by
  refine (integral_mono (hf.sub hg).abs ((hf.sub hF).abs.add (hF.sub hg).abs)
    (fun v => abs_sub_le _ (F v) _)).trans_eq ?_
  exact integral_add' (hf.sub hF).abs (hF.sub hg).abs

/-- Velocity L¹ error in the pair of capped gains, using truncated gains. -/
theorem gains (hL : 0 ≤ L) (hf : Close L δ f F) (hg : Close L δ g G)
    (ha : |multiplier a f - 1| ≤ δ) (hb : |multiplier b g - 1| ≤ δ)
    (he : (∫ v, |Qplus F F v - Qplus G G v|) ≤ δ) :
    (∫ v, |cappedGain a f v - cappedGain b g v|) ≤ δ * (2 * (L * L + 2 * L) + 1) := by
  have h₁ := hf.gain_error hL ha
  have h₂ := hg.gain_error hL hb
  have h₃ := integrable_gain hf.reduced hf.reduced
  have h₄ := integrable_gain hg.reduced hg.reduced
  have h₅ := cappedGain_int b hg.original
  have h₆ := chain (cappedGain_int a hf.original) h₅ h₃
  have h₇ := chain h₃ h₅ h₄
  simp_rw [abs_sub_comm (Qplus G G _) (cappedGain b g _)] at h₇
  linarith only [h₁,h₂,h₆,h₇,he]

/-- Error in the capped collision frequencies, using truncated masses. -/
theorem frequencies (hf : Close L δ f F) (hg : Close L δ g G)
    (ha : |multiplier a f - 1| ≤ δ) (hb : |multiplier b g - 1| ≤ δ)
    (he : |mass F - mass G| ≤ δ) :
    |frequency a f - frequency b g| ≤ δ * (2 * (L + 1) + 1) := by
  have ht := abs_sub_le (mass F) (mass G) (frequency b g)
  rw [abs_sub_comm (mass G) (frequency b g)] at ht
  linarith only [abs_sub_le (frequency a f) (mass F) (frequency b g),ht,he,
    hf.frequency_error ha,hg.frequency_error hb]

/-- Combined factor for a common tolerance on the four approximation
errors and on the two differences of truncated data. -/
def scale (V L : ℝ) : ℝ :=
  (2 * (L * L + 2 * L) + 1) + size V * (2 * (L + 1) + 1)

/-- Positivity of the scale for each nonnegative upper bound on the mass. -/
theorem scale_pos (V : ℝ) (hL : 0 ≤ L) : 0 < scale V L := by
  have := size_nonneg V
  unfold scale
  positivity

/-- A common tolerance for the truncated data, the multipliers, and
the two reduced collision quantities gives a bound on the cost. -/
theorem compare (V : ℝ) (hL : 0 ≤ L)
    (hf : Close L δ f F) (hg : Close L δ g G)
    (nf : ∀ v, 0 ≤ f v) (ng : ∀ v, 0 ≤ g v)
    (ha : |multiplier a f - 1| ≤ δ) (hb : |multiplier b g - 1| ≤ δ)
    (he : (∫ v, |Qplus F F v - Qplus G G v|) ≤ δ) (hm : |mass F - mass G| ≤ δ) :
    costBall V a b f g ≤ δ * scale V L := by
  refine (cost_gain V a b hf.original hg.original nf ng).trans ?_
  refine (add_le_add (gains hL hf hg ha hb he)
    (mul_le_mul_of_nonneg_left (frequencies hf hg ha hb hm) (size_nonneg V))).trans_eq ?_
  unfold scale
  ring

end BoltzmannBlowup.Fluid.Global.CostBound
