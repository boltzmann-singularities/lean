module

public import Landau.Hydro.Majorant
public import Landau.Hydro.Moments
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The limiting hydrodynamic profile

Section 4.2, equation (1.4) (`eq:hydro`). The limit distribution is
positive away from zero and has finite moments through order two. For
the sign of the limiting velocity we pair z with −z instead of using
the reflection in the plane orthogonal to b. Both preserve Lebesgue
measure and reverse the sign of the scalar product with b.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace Landau

/-- The limiting distribution is positive except at the zero velocity. -/
theorem H_pos (b : Vel) {z : Vel} (hz : z ≠ 0) : 0 < H b z :=
  mul_pos (one_div_pos.mpr (pow_pos (norm_pos_iff.mpr hz) 2)) (Phi_pos _)

/-- Measurability of the limiting velocity distribution. -/
theorem measurable_H (b : Vel) : Measurable (H b) := by
  unfold H
  exact (measurable_const.div (measurable_id.norm.pow_const 2)).mul
    (continuous_Phi.measurable.comp (measurable_id.norm.smul (measurable_const.add measurable_id)))

namespace Hydro

/-- Single velocities have zero Lebesgue measure. -/
theorem ae_ne (u : Vel) : ∀ᵐ z : Vel, z ≠ u := by simp [ae_iff]

/-- The same weighted majorant controls the limiting profile. -/
theorem H_bound (b : Vel) {z : Vel} (hz : z ≠ 0) :
    (1 + ‖z‖ ^ 2) * |H b z| ≤ majorant b z := by
  have hp := (continuous_Phi.tendsto _).comp
    ((tendsto_D_bracket_smul_div hz).smul (tendsto_const_nhds (x := b + z)))
  have ht := ((tendsto_radial hz).const_mul (1 + ‖z‖ ^ 2)).mul hp
  rw [abs_of_pos (H_pos b hz), H, ← mul_assoc]
  exact le_of_tendsto ht ((eventually_gt_atTop 0).mono fun _ hm => weighted_radial_le hm b hz)

private theorem integral_pos_of_ae_pos {g : Vel → ℝ} (hg : Integrable g)
    (hp : ∀ᵐ z, 0 < g z) : 0 < ∫ z, g z := by
  have hn : 0 ≤ᵐ[volume] g := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp he.symm
  obtain ⟨z, hz, heq⟩ := (hp.and hzero).exists
  exact hz.ne' heq

end Hydro

/-- Absolute convergence through the second moment for every limiting slice. -/
theorem H_moments (b : Vel) : FiniteVelocityMoments (H b) :=
  FiniteVelocityMoments.of_majorant (measurable_H b) (Hydro.integrable_majorant b)
    ((Hydro.ae_ne 0).mono fun _ hz => Hydro.H_bound b hz)

/-- The limiting mass density in (1.4) is strictly positive. -/
theorem rho_H_pos (b : Vel) : 0 < rho (H b) :=
  Hydro.integral_pos_of_ae_pos (H_moments b).mass ((Hydro.ae_ne 0).mono fun _ hz => H_pos b hz)

/-- The limiting temperature in (1.4) is strictly positive. -/
theorem theta_H_pos (b : Vel) : 0 < theta (H b) := by
  refine mul_pos (inv_pos.mpr (mul_pos (by norm_num) (rho_H_pos b)))
    (Hydro.integral_pos_of_ae_pos ((H_moments b).centered _) ?_)
  filter_upwards [Hydro.ae_ne 0, Hydro.ae_ne (bulk (H b))] with z hz hz'
  exact mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz')) 2) (H_pos b hz)

namespace Hydro

/-- Reflection strictly increases the limiting profile on the positive half-space. -/
theorem H_lt_neg {b z : Vel} (h : 0 < ⟪b, z⟫) : H b z < H b (-z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have hp := norm_pos_iff.mpr hz
  rw [H, H, norm_neg, ← sub_eq_add_neg]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  unfold Phi
  apply one_div_lt_one_div_of_lt (by positivity)
  apply pow_lt_pow_left₀ _ (by positivity) (by decide)
  apply add_lt_add_right
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.le, mul_pow, mul_pow, norm_sub_sq_real,
    norm_add_sq_real]
  exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hp _)

private def projection (b z : Vel) : ℝ := ⟪b, H b z • z⟫

private theorem pair_pos {b z : Vel} (h : 0 < ⟪b, z⟫) :
    0 < -(projection b z + projection b (-z)) := by
  rw [projection, projection, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
  linarith only [mul_lt_mul_of_pos_right (H_lt_neg h) h]

private theorem pair_nonneg (b z : Vel) :
    0 ≤ -(projection b z + projection b (-z)) := by
  rcases lt_trichotomy 0 ⟪b, z⟫ with h | h | h
  · exact (pair_pos h).le
  · simp [projection, real_inner_smul_right, ← h]
  · have h' : 0 < ⟪b, -z⟫ := by rw [inner_neg_right]; exact neg_pos.mpr h
    simpa only [neg_neg, add_comm (projection b (-z))] using (pair_pos h').le

/-- The limiting momentum has a strictly negative component along b. -/
theorem inner_momentum_H_neg {b : Vel} (hb : b ≠ 0) : ⟪b, momentum (H b)⟫ < 0 := by
  have hi : Integrable (projection b) := (H_moments b).momentum.const_inner b
  have hopen : IsOpen {z : Vel | 0 < ⟪b, z⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hU := hopen.measure_pos volume ⟨b, real_inner_self_pos.mpr hb⟩
  have hpos : 0 < ∫ z, -(projection b z + projection b (-z)) := by
    apply (integral_pos_iff_support_of_nonneg (pair_nonneg b) (hi.add hi.comp_neg).neg).mpr
    exact hU.trans_le (measure_mono fun _ hz => Function.mem_support.mpr (pair_pos hz).ne')
  rw [integral_neg, integral_add hi hi.comp_neg, integral_neg_eq_self] at hpos
  unfold momentum
  rw [← integral_inner (H_moments b).momentum]
  change (∫ z, projection b z) < 0
  linarith only [hpos]

end Hydro

/-- The limiting bulk velocity points inward in the sense of (1.4). -/
theorem inner_bulk_H_neg {b : Vel} (hb : b ≠ 0) : ⟪b, bulk (H b)⟫ < 0 := by
  rw [bulk, real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (rho_H_pos b)) (Hydro.inner_momentum_H_neg hb)

end Landau
