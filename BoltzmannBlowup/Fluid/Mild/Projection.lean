module

public import BoltzmannBlowup.Fluid.Mild.Transport

/-!
# Projecting a line onto its velocity

Section 6, `sec:conclude` before `eq:error`. Two line estimates are
needed. A power above one has finite integral on the whole line at
the reciprocal speed scale. The power b below one gives a uniform
bound on bounded time intervals, decaying with speed to power b.
The main declarations are `projected_spatial` and `spatial_flight_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_le_norm norm_le_bracket bracket_one)

namespace BoltzmannBlowup.Fluid.Mild

/-- Distance to the centre of the projected line is bounded by the
norm of the full vector. Zero velocity is allowed. -/
theorem projected_line (x v : Vel) :
    ∃ a : ℝ, ∀ s : ℝ, ‖v‖ * |s - a| ≤ ‖x + s • v‖ := by
  by_cases hv : v = 0
  · exact ⟨0,fun s => by simp [hv]⟩
  have hp := norm_pos_iff.mpr hv
  let a := -⟪v, x⟫ / ‖v‖ ^ 2
  refine ⟨a,fun s => ?_⟩
  have he : ⟪v, x + s • v⟫ = ‖v‖ ^ 2 * (s - a) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    unfold a
    field_simp
    ring
  have h := abs_real_inner_le_norm v (x + s • v)
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),sq,mul_assoc] at h
  exact le_of_mul_le_mul_left h hp

/-- The integrable power used for the narrow component of the gas. -/
theorem projected_eight :
    ∃ C : ℝ, 0 < C ∧ ∀ x v : Vel, v ≠ 0 → IntegralBound volume
      (fun s : ℝ => bracket (x + s • v) ^ (-(8 : ℝ))) (‖v‖⁻¹ * C) := by
  let f := fun s : ℝ => (1 + ‖s‖ ^ 2) ^ (-(8 : ℝ) / 2)
  have hf : Integrable f := integrable_rpow_neg_one_add_norm_sq (by simp)
  have hp (s : ℝ) : 0 ≤ f s := by unfold f; positivity
  let C := 1 + ∫ s, f s
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hp)
  have hb : IntegralBound volume f C :=
    IntegralBound.of_nonneg hp hf (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,hC,fun x v hv => ?_⟩
  obtain ⟨a,ha⟩ := projected_line x v
  have hr := hb.affine (-(‖v‖ * a)) (norm_pos_iff.mpr hv).ne'
  rw [abs_of_nonneg (norm_nonneg _),Module.finrank_self,pow_one] at hr
  refine hr.mono (fun s => ?_)
  unfold f
  rw [abs_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _),
    bracket, ← Real.rpow_div_two_eq_sqrt (-(8 : ℝ)) (by positivity : 0 ≤ 1 + ‖x + s • v‖ ^ 2)]
  have hs : ‖-(‖v‖ * a) + ‖v‖ • s‖ ≤ ‖x + s • v‖ := by
    rw [smul_eq_mul, show -(‖v‖ * a) + ‖v‖ * s = ‖v‖ * (s - a) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact ha s
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hs 2) _) (by norm_num)

/-- Affine form of the backward characteristic. -/
theorem freeX_affine (ε t s : ℝ) (x v : Vel) :
    freeX ε (s - t) x v = freeX ε (-t) x v + s • (ε⁻¹ • v) := by
  rw [smul_smul, ← div_eq_mul_inv, ← freeX, freeX_add, sub_eq_add_neg]

/-- A uniform majorant for the spatial decay along the fast flights. -/
theorem projected_spatial {ε : ℝ} (hε : 0 < ε) (t : ℝ) (x v : Vel) :
    ∃ a : ℝ, ∀ s : ℝ, s ≠ a →
      bracket (freeX ε (s - t) x v) ^ (-transportB) ≤
        (1 + ε) ^ transportB * bracket v ^ (-transportB) * timeWeight a s := by
  obtain ⟨a,ha⟩ := projected_line (freeX ε (-t) x v) (ε⁻¹ • v)
  refine ⟨a,fun s hs => ?_⟩
  have hx := ha s
  rw [← freeX_affine, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at hx
  have hX := norm_le_bracket (freeX ε (s - t) x v)
  have hv := bracket_pos v
  have hc := timeScale_pos hs
  have hu : timeScale a s ≤ 1 := min_le_left _ _
  have hd : timeScale a s ≤ |s - a| := by rw [abs_sub_comm]; exact min_le_right _ _
  have hm : ‖v‖ * timeScale a s ≤ ε * bracket (freeX ε (s - t) x v) := by
    refine (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_
    have hy := mul_le_mul_of_nonneg_left (hx.trans hX) hε.le
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hy
  have he : bracket v * timeScale a s ≤ (1 + ε) * bracket (freeX ε (s - t) x v) := by
    refine (mul_le_mul_of_nonneg_right (bracket_le_norm v) hc.le).trans ?_
    linarith only [hm, hu.trans (bracket_one (freeX ε (s - t) x v))]
  have hb := decay_compare (mul_pos hv hc) (bracket_pos _)
    (by positivity : 0 < 1 + ε) transportB_pos.le he
  rwa [Real.mul_rpow hv.le hc.le, ← mul_assoc] at hb

/-- The time integral of the broad spatial factor gains b powers of
the output speed, with no dependence on the initial position. -/
theorem spatial_flight_integral {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ x v : Vel,
      IntegralBound (volume.restrict (Icc 0 t))
        (fun s => bracket (freeX ε (s - t) x v) ^ (-transportB))
        (C * bracket v ^ (-transportB)) := by
  obtain ⟨A,hA,ha⟩ := timeWeight_uniform
  refine ⟨(1 + ε) ^ transportB * (T + A), by positivity, fun t ht x v => ?_⟩
  obtain ⟨a,h⟩ := projected_spatial hε t x v
  have hv := bracket_pos v
  have hb := (ha a 0 t ht.1).const_mul (by positivity :
    0 ≤ (1 + ε) ^ transportB * bracket v ^ (-transportB))
  refine IntegralBound.enlarge (hb.mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with s hs
    rw [abs_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)]
    exact (h s hs).trans (le_abs_self _)
  · rw [sub_zero, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) (by positivity)) (by positivity)

end BoltzmannBlowup.Fluid.Mild
