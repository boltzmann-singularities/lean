module

public import BoltzmannBlowup.Fluid.GainCompact.Main
public import BoltzmannBlowup.Fluid.Capped.Velocity

/-!
# Removing a high density cap at bounded velocity mass

For Remark 4 after `sec:conclude`, a common mass bound makes the
difference between the multiplier and one uniformly small. The
velocity L¹ Lipschitz estimate for the gain then allows simultaneous
truncation of the density and removal of the cap.
The main declarations are `Close.frequency_error` and `Close.gain_error`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Global.CostBound

open GainCompact

variable {f g : Vel → ℝ} {L a r δ : ℝ}

/-- Capping multiplier at a velocity slice. -/
def multiplier (a : ℝ) (f : Vel → ℝ) := Capped.factor a (mass f)

/-- Capped gain as a velocity function. -/
def cappedGain (a : ℝ) (f : Vel → ℝ) (v : Vel) := multiplier a f * Qplus f f v

/-- Frequency in the loss term of the capped equation. -/
def frequency (a : ℝ) (f : Vel → ℝ) := multiplier a f * mass f

/-- The capped gain is integrable when the input is integrable. -/
theorem cappedGain_int (a : ℝ) (hf : Integrable f) : Integrable (cappedGain a f) :=
  (integrable_gain hf hf).const_mul _

/-- Removing the cap costs at most the mass divided by the cap. -/
theorem factor_error (ha : 0 < a) (hr : 0 ≤ r) :
    |Capped.factor a r - 1| ≤ r / a := by
  have he : 1 - Capped.factor a r = Capped.factor a r * (r / a) := by
    have hi := inv_mul_cancel₀ (Capped.denominator ha hr).ne'
    unfold Capped.factor
    linarith only [hi]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Capped.factor_le ha hr)),he]
  exact mul_le_of_le_one_left (div_nonneg hr ha.le) (Capped.factor_le ha hr)

/-- Absolute mass controls the multiplier error uniformly at large caps. -/
theorem multiplier_small (hL : 0 < L) (hδ : 0 < δ)
    (hr : 0 ≤ mass f) (hb : mass f ≤ L) (ha : L/δ ≤ a) :
    |multiplier a f - 1| ≤ δ := by
  have h := (div_pos hL hδ).trans_le ha
  refine (factor_error h hr).trans ((div_le_iff₀ h).mpr (hb.trans ?_))
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp ha

/-- Velocity approximation of an integrable density, with a common
bound on the two absolute masses. -/
structure Close (L δ : ℝ) (f g : Vel → ℝ) : Prop where
  /-- Integrability of the density. -/
  original : Integrable f
  /-- Integrability of the approximation. -/
  reduced : Integrable g
  /-- Absolute mass bound on the density. -/
  bound : (∫ v, |f v|) ≤ L
  /-- Absolute mass bound on the approximation. -/
  bound_reduced : (∫ v, |g v|) ≤ L
  /-- Accuracy in velocity L¹. -/
  error : (∫ v, |f v - g v|) ≤ δ

namespace Close

/-- Error in the capped loss frequency. -/
theorem frequency_error (h : Close L δ f g) (hm : |multiplier a f - 1| ≤ δ) :
    |frequency a f - mass g| ≤ δ * (L + 1) := by
  have hf : |mass f| ≤ L := abs_integral_le_integral_abs.trans h.bound
  have he : |mass f - mass g| ≤ δ := by
    rw [mass, mass, ← integral_sub h.original h.reduced]
    exact abs_integral_le_integral_abs.trans h.error
  refine (abs_sub_le _ (mass f) _).trans ?_
  rw [frequency, ← sub_one_mul, abs_mul, mul_add, mul_one]
  exact add_le_add (mul_le_mul hm hf (abs_nonneg _) ((abs_nonneg _).trans hm)) he

/-- Error in the capped gain. -/
theorem gain_error (h : Close L δ f g) (hL : 0 ≤ L)
    (hm : |multiplier a f - 1| ≤ δ) :
    (∫ v, |cappedGain a f v - Qplus g g v|) ≤ δ * (L * L + 2 * L) := by
  have hi := integrable_gain h.original h.original
  have hj := integrable_gain h.reduced h.reduced
  have hq := (gain_norm h.original h.original).trans
    (mul_le_mul h.bound h.bound (integral_nonneg fun _ => abs_nonneg _) hL)
  have hd := gain_lipschitz_of_mass h.original h.reduced h.bound h.bound_reduced
  have h₁ : (∫ v, |cappedGain a f v - Qplus f f v|) ≤ δ * (L * L) := by
    simp only [cappedGain, ← sub_one_mul, abs_mul, integral_const_mul]
    exact mul_le_mul hm hq (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hm)
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left h.error (by positivity))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((cappedGain_int a h.original).sub hi).abs.add (hi.sub hj).abs)
    (ae_of_all _ fun v => abs_sub_le _ (Qplus f f v) _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ((cappedGain_int a h.original).sub hi).abs (hi.sub hj).abs]
  simp only [Pi.sub_apply]
  linarith only [h₁,h₂]

end Close

end BoltzmannBlowup.Fluid.Global.CostBound
