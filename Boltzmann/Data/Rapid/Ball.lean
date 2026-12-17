module

public import Boltzmann.Data.Povzner.Limit
public import Boltzmann.Data.RapidDef
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# From transported moments to pointwise decay

After `eq:mom` (5.1) in §5, rapid decay follows from a uniform Lipschitz constant
and arbitrary moments. For k = H^N or k = V^N we integrate on the phase ball of
radius 1/k. Its volume cancels the sixth power of k. This argument includes zeros
of the gas.

The central results are `Mode.comparable`, `volume_ball` and `pointwise_decay`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open Geometry MeasureTheory Set Metric Filter

/-- Two points within unit phase distance have comparable weights. -/
theorem Mode.comparable (d : Mode) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (z w : Vel × Vel) (hw : ‖w - z‖ ≤ 1) :
    d.weight t z.1 z.2 ≤ 3 * d.weight t w.1 w.2 := by
  rw [Prod.norm_def] at hw
  have hx : ‖w.1 - z.1‖ ≤ 1 := le_trans (le_max_left _ _) hw
  have hv : ‖w.2 - z.2‖ ≤ 1 := le_trans (le_max_right _ _) hw
  cases d with
  | velocity =>
    rw [Mode.weight_velocity]
    have h := bracket_sub z.2 (w.2 - z.2)
    rw [add_sub_cancel] at h
    linarith only [h, hv, one_le_bracket w.2]
  | spatial =>
    rw [Mode.weight_spatial]
    have hu : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hs : ‖Y t w.1 w.2 - Y t z.1 z.2‖ ≤ 2 := by
      rw [Y, Y, add_sub_add_comm, ← smul_sub]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      linarith only [hx, hv, mul_le_of_le_one_left (norm_nonneg (w.2 - z.2)) hu]
    have h := bracket_sub (Y t z.1 z.2) (Y t w.1 w.2 - Y t z.1 z.2)
    rw [add_sub_cancel] at h
    unfold H
    linarith only [h, hs, one_le_bracket (Y t w.1 w.2)]

/-- Volume of the unit phase ball for the product norm. -/
def unitVolume : ℝ := volume.real (ball (0 : Vel × Vel) 1)

/-- Strict positivity of the phase ball volume. -/
theorem unitVolume_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

/-- Scaling formula in six real dimensions. -/
theorem volume_ball (z : Vel × Vel) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) = r ^ 6 * unitVolume := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  obtain ⟨x, v⟩ := z
  unfold unitVolume
  change volume.real (ball (x, v) r) = r ^ 6 * volume.real (ball ((0, 0) : Vel × Vel) 1)
  rw [← ball_prod_same, ← ball_prod_same, measureReal_def, measureReal_def,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.addHaar_ball_of_pos volume x hr, Measure.addHaar_ball_of_pos volume v hr, hd]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 3)]
  ring

private theorem integrated_ball_bound {g : Vel × Vel → ℝ} {C k a : ℝ}
    (h : IntegralBound g C volume) (hg : ∀ w, 0 ≤ g w)
    (hk : 0 < k) (z : Vel × Vel)
    (hball : ∀ w ∈ ball z k⁻¹, k ^ 6 * a ≤ g w) :
    a ≤ C / unitVolume := by
  have hc : IntegrableOn (fun _ => k ^ 6 * a) (ball z k⁻¹) :=
    integrableOn_const measure_ball_lt_top.ne
  have hb := (setIntegral_mono_on hc h.integrable.integrableOn measurableSet_ball hball).trans
    ((setIntegral_le_integral h.integrable (Eventually.of_forall hg)).trans h.le)
  rw [setIntegral_const, smul_eq_mul, volume_ball z (by positivity)] at hb
  apply (le_div_iff₀ unitVolume_pos).mpr
  apply le_trans _ hb
  exact le_of_eq (by field_simp)

/-- A pointwise weighted bound from a gradient bound and a single moment.
The power of seven accounts for the six-dimensional ball volume. -/
theorem pointwise_decay (d : Mode) (N : ℕ) {t B C : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    {f : Vel × Vel → ℝ} (hf : Differentiable ℝ f) (hf0 : ∀ z, 0 ≤ f z)
    (hB : 0 ≤ B) (hgrad : ∀ z, ‖fderiv ℝ f z‖ ≤ B)
    (hm : IntegralBound (fun z : Vel × Vel => d.weight t z.1 z.2 ^ (7 * N) * f z) C volume)
    (z : Vel × Vel) :
    d.weight t z.1 z.2 ^ N * f z ≤ B + (3 ^ (7 * N) * C) / unitVolume := by
  let k := d.weight t z.1 z.2 ^ N
  have hk : 1 ≤ k := one_le_pow₀ (d.one_le_weight t z.1 z.2)
  have hk' := zero_lt_one.trans_le hk
  rw [add_comm, ← sub_le_iff_le_add]
  apply integrated_ball_bound (hm.const_mul (show 0 ≤ (3 : ℝ) ^ (7 * N) by positivity))
    (fun w => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (d.weight_pos _ _ _).le _) (hf0 w))) hk' z
  intro w hw
  have hw' : ‖w - z‖ ≤ k⁻¹ := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hw).le
  have hcomp := d.comparable ht z w (hw'.trans (inv_le_one_of_one_le₀ hk))
  have hdiff : f z - f w ≤ B * k⁻¹ := by
    have hl := (convex_univ : Convex ℝ (univ : Set (Vel × Vel))).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hf x) (fun x _ => hgrad x) (mem_univ w) (mem_univ z)
    rw [norm_sub_rev z w, Real.norm_eq_abs] at hl
    exact (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hw' hB))
  have hl : k * f z - B ≤ k * f w := by
    have hh := mul_le_mul_of_nonneg_left hdiff hk'.le
    rw [← mul_assoc, mul_comm k B, mul_assoc, mul_inv_cancel₀ hk'.ne', mul_one] at hh
    linarith only [hh]
  apply (mul_le_mul_of_nonneg_left hl (pow_nonneg hk'.le 6)).trans
  have hv : k ^ 6 * k ≤ (3 * d.weight t w.1 w.2) ^ (7 * N) := by
    rw [← pow_succ]
    unfold k
    rw [← pow_mul, Nat.mul_comm N]
    exact pow_le_pow_left₀ (d.weight_pos _ _ _).le hcomp _
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right hv (hf0 w)

end Boltzmann.Povzner
