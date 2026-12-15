module

public import BoltzmannBlowup.Compression.Maxwellian
public import BoltzmannBlowup.Characteristics.LossLine
public import BoltzmannBlowup.Collision.Product
public import BoltzmannBlowup.Regularity.Weights
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The collision frequency for Nikol'skii's compression

For §1.1, equation (1.1) (`eq:boltzmann`), make the change of variable
u = (1−t)(w−v) in the loss. Its remaining velocity integral depends
only on x + (1−t)v. This gives both absolute integrability in w and
local time integrability along every characteristic before the focus.

Main declarations `compression_frequency_integrable`, `compression_loss`
and `compression_loss_on_line`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set

namespace BoltzmannBlowup

/-- The time-independent Gaussian moment in the scaled frequency. -/
def compressionMoment (k : Kernel) (a : Vel) : ℝ :=
  ∫ u : Vel, speed k u * Real.exp (-‖a + u‖ ^ 2)

private theorem half_gaussian_integrable :
    Integrable (fun u : Vel => Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel)
    (by norm_num : (0 : ℝ) < 1 / 2)
  by_contra hn
  rw [integral_undef hn] at h
  exact (show 0 < (π / (1 / 2)) ^ (Module.finrank ℝ Vel / 2 : ℝ) by positivity).ne h

/-- The Gaussian absorbs the whole relative speed for 0 ≤ γ ≤ 1. -/
theorem compression_moment_integrable (k : Kernel) (a : Vel) :
    Integrable (fun u : Vel => speed k u * Real.exp (-‖a + u‖ ^ 2)) := by
  obtain ⟨C, hC, hc⟩ := Regular.poly_exp 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hi := (half_gaussian_integrable.comp_add_left a).const_mul ((1 + ‖a‖) * C)
  have hm : Measurable (fun u : Vel => speed k u * Real.exp (-‖a + u‖ ^ 2)) := by
    unfold speed
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have hs : speed k u ≤ (1 + ‖a‖) * (1 + ‖a + u‖) := by
    have hu : ‖u‖ ≤ ‖a + u‖ + ‖a‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (a + u) a
    have h : bracket u ≤ 1 + ‖u‖ := by
      nlinarith only [bracket_sq u, norm_nonneg u]
    refine (speed_le_bracket k u).trans (h.trans ?_)
    nlinarith only [hu, mul_nonneg (norm_nonneg a) (norm_nonneg (a + u))]
  have he := hc _ (norm_nonneg (a + u))
  rw [pow_one] at he
  rw [Real.norm_of_nonneg (mul_nonneg (speed_nonneg k u) (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_left he (by positivity))) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private theorem compression_loss_factor (k : Kernel) {t : ℝ} (ht : t < 1) (x v w : Vel) :
    ‖v - w‖ ^ k.γ * compression t x w =
      (1 - t) ^ (-k.γ) * (speed k ((1 - t) • (w - v)) *
        Real.exp (-‖focusY t x v + (1 - t) • (w - v)‖ ^ 2)) := by
  have ha := sub_pos.mpr ht
  have he : focusY t x v + (1 - t) • (w - v) = focusY t x w := by
    rw [smul_sub, focusY, focusY, add_assoc, add_sub_cancel]
  rw [he, speed, norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _),
    Real.rpow_neg ha.le, ← mul_assoc, inv_mul_cancel_left₀
      (Real.rpow_pos_of_pos ha k.γ).ne', norm_sub_rev w v]
  rfl

/-- The loss integral in velocity exists at every point before the focus. -/
theorem compression_frequency_integrable (k : Kernel) {t : ℝ} (ht : t < 1) (x v : Vel) :
    Integrable (fun w => ‖v - w‖ ^ k.γ * compression t x w) := by
  have hi := (integrable_comp_smul_iff volume _ (sub_pos.mpr ht).ne').mpr
    (compression_moment_integrable k (focusY t x v))
  exact ((hi.comp_sub_right v).const_mul ((1 - t) ^ (-k.γ))).congr
    (Eventually.of_forall fun w => (compression_loss_factor k ht x v w).symm)

/-- Exact scaling of the frequency for t < 1, with p = 3 + γ. -/
theorem compression_loss (k : Kernel) {t : ℝ} (ht : t < 1) (x v : Vel) :
    loss k compression t x v =
      (1 - t) ^ (-degree k) * compressionMoment k (focusY t x v) := by
  let F := fun u => speed k u * Real.exp (-‖focusY t x v + u‖ ^ 2)
  have ha := sub_pos.mpr ht
  have he : (∫ w : Vel, F ((1 - t) • (w - v))) =
      ((1 - t) ^ 3)⁻¹ * compressionMoment k (focusY t x v) := by
    rw [integral_sub_right_eq_self (fun w : Vel => F ((1 - t) • w)) v,
      Measure.integral_comp_smul_of_nonneg volume F _ (hR := ha.le),
      show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul]
    rfl
  unfold loss
  simp_rw [compression_loss_factor k ht x v]
  change (∫ w : Vel, (1 - t) ^ (-k.γ) * F ((1 - t) • (w - v))) = _
  rw [integral_const_mul, he, degree, Real.rpow_neg ha.le, Real.rpow_neg ha.le,
    Real.rpow_add ha, Real.rpow_ofNat, mul_inv]
  ring

/-- The Gaussian moment stays fixed along each free line. -/
theorem compression_loss_on_line (k : Kernel) {t : ℝ} (ht : t < 1) (y v : Vel) :
    loss k compression t (y + t • v) v =
      (1 - t) ^ (-degree k) * compressionMoment k (y + v) := by
  rw [compression_loss k ht]
  have he : focusY t (y + t • v) v = y + v := by unfold focusY; module
  rw [he]

/-- Along each characteristic the frequency is locally integrable before
time one, including on intervals that start at negative time. -/
theorem compression_loss_time (k : Kernel) {a b : ℝ} (hb : b < 1) (y v : Vel) :
    IntegrableOn (fun t => loss k compression t (y + t • v) v) (Icc a b) := by
  have hc : ContinuousOn (fun t : ℝ => (1 - t) ^ (-degree k)) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun _ ht =>
      Or.inl (sub_pos.mpr (lt_of_le_of_lt ht.2 hb)).ne'
  have hi : IntegrableOn (fun t => (1 - t) ^ (-degree k) * compressionMoment k (y + v))
      (Icc a b) := (hc.mul continuousOn_const).integrableOn_Icc
  refine hi.congr_fun ?_ measurableSet_Icc
  exact fun t ht => (compression_loss_on_line k (lt_of_le_of_lt ht.2 hb) y v).symm

end BoltzmannBlowup
