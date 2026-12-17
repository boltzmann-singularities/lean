module

public import BoltzmannSoft.Compression.Maxwellian
public import BoltzmannSoft.Mild.Radial

/-!
# The collision frequency for Nikol'skii's compression

For §1.1, equation (1.1) (`eq:be`), make the change of variable
u = (1−t)(w−v) in the loss. Its remaining velocity integral depends
only on x + (1−t)v. This gives both absolute integrability in w and
local time integrability along every characteristic before the focus.

Main declarations `compression_frequency_integrable`, `compression_loss`
and `compression_loss_on_line`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set

namespace BoltzmannSoft

/-- The time-independent Gaussian moment in the scaled frequency. -/
def compressionMoment (k : Kernel) (a : Vel) : ℝ :=
  ∫ u : Vel, speed k u * Real.exp (-‖a + u‖ ^ 2)

/-- The soft singularity is locally integrable and the translated Gaussian
controls the tail. -/
theorem compression_moment_integrable (k : Kernel) (a : Vel) :
    Integrable (fun u : Vel => speed k u * Real.exp (-‖a + u‖ ^ 2)) := by
  have hi : Integrable (fun u : Vel => Real.exp (-‖a + u‖ ^ 2)) := by
    simpa only [focusY,sub_zero,one_smul] using
      focus_gaussian_integrable (by norm_num : (0:ℝ) ≠ 1) a
  have hb (u : Vel) : ‖Real.exp (-‖a + u‖ ^ 2)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  simpa only [speed,zero_sub,norm_neg] using speed_mul_integrable k 0 hi hb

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

end BoltzmannSoft
