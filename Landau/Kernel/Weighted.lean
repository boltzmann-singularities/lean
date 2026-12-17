module

public import Landau.Kernel.Localisation

/-!
# Incoming profile derivatives in the Coulomb potential

The estimate `Hj_estimate` proves `eq:Hj` of §4 with constant 32π.
Below M, concavity of L pays for the logarithm at the cost of a locally
integrable half power. Above M, the shrinking spatial width absorbs the
entire factor B D³. The intermediate orders follow by monotonicity of D
on the two regions. This avoids the dyadic summation in the manuscript.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau

namespace Kernel

/-- In the inner ball the logarithmic comparison is paid by a half power. -/
theorem half_comparison {r m d : ℝ} (hd : 0 < d) (hdr : d ≤ r) (hrm : r ≤ m) :
    √d * √(L m) ≤ √m * √(L r) := by
  have hm := hd.trans_le (hdr.trans hrm)
  have h := (L_ratio_lower hm hd.le (hdr.trans hrm)).trans
    (L_strictMonoOn.monotoneOn hd.le (hd.trans_le hdr).le hdr)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, mul_comm (L r)] at h
  simpa only [Real.sqrt_mul hd.le, Real.sqrt_mul hm.le] using Real.sqrt_le_sqrt h

/-- Low velocities at differential order one. -/
theorem low_one {s : ℝ} {y v u : Vel} (hr : bracket (v - u) ≤ M s)
    {d : ℝ} (hd : 0 < d) (hdu : d ≤ ‖u‖) (hdv : d ≤ ‖v - u‖) :
    coulomb s y v u * D (bracket (v - u)) ≤ Hstar 1 s / √(M s) * half (M s) d := by
  have hp := bracket_pos (v - u)
  have hm := M_pos s
  have hL := L_pos hp.le
  have hM := L_pos hm.le
  have hdr := hdv.trans (norm_le_bracket _)
  have h := half_comparison hd hdr hr
  have hD := D_pos hp
  calc
    _ ≤ d⁻¹ * B (bracket (v - u)) * D (bracket (v - u)) := mul_le_mul_of_nonneg_right
      (mul_le_mul (inv_anti₀ hd hdu) (P_le_B _ _) (P_pos _ _).le (by positivity)) hD.le
    _ = d⁻¹ * (1 / (bracket (v - u) * √(L (bracket (v - u))))) := by
      rw [mul_assoc, B_mul_D hp]
    _ ≤ d⁻¹ * (1 / (d * √(L (bracket (v - u))))) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hdr (by positivity))) (by positivity)
    _ ≤ _ := by
      rw [Hstar_one, half, indicator_of_mem (show d ∈ Iic (M s) from hdr.trans hr)]
      field_simp
      have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (M s))
      rw [← mul_assoc (√(M s)) (√(M s)), Real.mul_self_sqrt hm.le] at h'
      linarith

/-- All positive differential orders on the low-velocity ball. -/
theorem low_weighted {s : ℝ} {y v u : Vel} (hr : bracket (v - u) ≤ M s)
    {d : ℝ} (hd : 0 < d) (hdu : d ≤ ‖u‖) (hdv : d ≤ ‖v - u‖)
    {j : ℕ} (hj : 1 ≤ j) :
    coulomb s y v u * D (bracket (v - u)) ^ j ≤ Hstar j s / √(M s) * half (M s) d := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hD := D_pos (bracket_pos (v - u))
  have h := D_strictMonoOn.monotoneOn (bracket_pos _).le (M_pos s).le hr
  rw [pow_add, pow_one, ← mul_assoc, Hstar_add]
  have hp := Hstar_pos 1 s
  exact (mul_le_mul (low_one hr hd hdu hdv) (pow_le_pow_left₀ hD.le h i)
    (pow_nonneg hD.le _) (mul_nonneg (by positivity) (half_nonneg _ _))).trans_eq (by ring)

/-- Third differential order above the focusing scale. The factor `B D³ = r`
is exactly cancelled by the additional spatial localisation. -/
theorem high_three {s : ℝ} (hs : 0 < s) {y v u : Vel} (hr : M s ≤ bracket (v - u))
    {d : ℝ} (hd : 0 < d) (hdu : d ≤ ‖u‖) (hdy : d ≤ ‖s⁻¹ • y - u‖) :
    coulomb s y v u * D (bracket (v - u)) ^ 3 ≤
      M s * Hstar 3 s * wide (M s) d := by
  have hp := bracket_pos (v - u)
  have hm := M_pos s
  have hD := D_pos hp
  have hx : bracket (v - u) / d * d ^ 2 ≤ M s ^ 2 * (1 + ‖arg s y v u‖ ^ 2) := by
    have hz := high_arg hs hr hdy
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    exact hz.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖arg s y v u‖ - 1)]) (sq_nonneg _))
  calc
    _ ≤ d⁻¹ * (B (bracket (v - u)) * Phi (arg s y v u)) * D (bracket (v - u)) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (inv_anti₀ hd hdu)
        (P_le_B_mul_Phi _ _) (P_pos _ _).le (by positivity)) (by positivity)
    _ = (B (bracket (v - u)) * D (bracket (v - u)) ^ 3) / d * Phi (arg s y v u) := by ring
    _ = bracket (v - u) / d * Phi (arg s y v u) := by rw [B_mul_D_cube hp]
    _ ≤ M s ^ 2 * M s ^ 2 * wide (M s) d :=
      wide_high hm hd (sq_nonneg _) (high_arg_dist hs hr hd.le hdy) hx
    _ = _ := by rw [Hstar_three]; ring

/-- Every differential order from zero through three above the focusing scale. -/
theorem high_weighted {s : ℝ} (hs : 0 < s) {y v u : Vel} (hr : M s ≤ bracket (v - u))
    {d : ℝ} (hd : 0 < d) (hdu : d ≤ ‖u‖) (hdy : d ≤ ‖s⁻¹ • y - u‖)
    {j : ℕ} (hj : j ≤ 3) :
    coulomb s y v u * D (bracket (v - u)) ^ j ≤ M s * Hstar j s * wide (M s) d := by
  have hD := D_pos (M_pos s)
  have hD' := D_pos (bracket_pos (v - u))
  have h := D_strictMonoOn.monotoneOn (M_pos s).le (bracket_pos _).le hr
  apply (mul_le_mul_iff_left₀ (pow_pos hD (3 - j))).mp
  calc
    _ ≤ coulomb s y v u * D (bracket (v - u)) ^ j * D (bracket (v - u)) ^ (3 - j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le h _)
        (mul_nonneg (coulomb_nonneg _ _ _ _) (by positivity))
    _ = coulomb s y v u * D (bracket (v - u)) ^ 3 := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    _ ≤ M s * Hstar 3 s * wide (M s) d := high_three hs hr hd hdu hdy
    _ = _ := by
      rw [show Hstar 3 s = D (M s) ^ (3 - j) * Hstar j s by
        rw [← Hstar_add, Nat.add_sub_of_le hj]]
      ring

/-- The incoming weight as a measurable function of the collision variable. -/
theorem weighted_measurable (s : ℝ) (y v : Vel) (j : ℕ) :
    Measurable (fun u => coulomb s y v u * D (bracket (v - u)) ^ j) := by
  have h := continuous_bracket.comp (show Continuous (fun u : Vel => v - u) by fun_prop)
  have hD := D_continuousOn.comp_continuous h (fun u => (bracket_pos _).le)
  exact (coulomb_measurable s y v).mul (hD.pow j).measurable

/-- The low and high velocity regions have a common integrated size.
Each contributes at most 16π Hⱼ*. -/
theorem weighted_bound {s : ℝ} (hs : 0 < s) (y v : Vel) {j : ℕ} (hj : j ∈ Icc 1 3) :
    Bound (fun u => coulomb s y v u * D (bracket (v - u)) ^ j) (32 * π * Hstar j s) := by
  have hm := M_pos s
  have hp := Hstar_pos j s
  have h₁ := ((half_bound hm).pair v).mul (by positivity : 0 ≤ Hstar j s / √(M s))
  have h₂ := ((wide_bound hm).pair (s⁻¹ • y)).mul (by positivity : 0 ≤ M s * Hstar j s)
  refine ((h₁.add h₂).trans (le_of_eq ?_)).mono
    (fun u => mul_nonneg (coulomb_nonneg _ _ _ _)
      (pow_nonneg (D_pos (bracket_pos _)).le _))
    (weighted_measurable s y v j).aestronglyMeasurable ?_
  · field_simp
    ring
  · filter_upwards [volume.ae_ne (0 : Vel), volume.ae_ne v,
      volume.ae_ne (s⁻¹ • y)] with u hu huv huy
    rcases le_total (bracket (v - u)) (M s) with hr | hr
    · refine le_add_of_le_of_nonneg ?_ (h₂.nonneg u)
      rw [mul_add]
      exact le_pair (f := fun d => Hstar j s / √(M s) * half (M s) d)
        (fun d _ => mul_nonneg (by positivity) (half_nonneg _ _)) hu huv
        (fun _ hd hdu hdv => low_weighted hr hd hdu hdv hj.1)
    · refine le_add_of_nonneg_of_le (h₁.nonneg u) ?_
      rw [mul_add]
      exact le_pair (f := fun d => M s * Hstar j s * wide (M s) d)
        (fun d _ => mul_nonneg (by positivity) (wide_nonneg _ _)) hu huy
        (fun _ hd hdu hdy => high_weighted hs hr hd hdu hdy hj.2)

end Kernel

/-- Explicit constant version of the incoming derivative estimate `eq:Hj`. -/
theorem Hj_le {s : ℝ} (hs : 0 < s) (y v : Vel) {j : ℕ} (hj : j ∈ Icc 1 3) :
    (∫ u, coulomb s y v u * D (bracket (v - u)) ^ j) ≤ 32 * π * Hstar j s :=
  (Kernel.weighted_bound hs y v hj).le

/-- The three bounds in `eq:Hj` hold with a single numerical constant. -/
theorem Hj_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ j ∈ Icc (1 : ℕ) 3, ∀ s, 0 < s → ∀ y v,
      (∫ u, coulomb s y v u * D (bracket (v - u)) ^ j) ≤ C * Hstar j s :=
  ⟨32 * π, by positivity, fun _ hj _ hs y v => Hj_le hs y v hj⟩

end Landau
