module

public import BoltzmannBlowup.Characteristics.Cylinder
public import BoltzmannBlowup.Characteristics.Polar
public import BoltzmannBlowup.Collision.Product

/-!
# The two spherical estimates in (2.4)

On the unit sphere Q is the product of the outgoing brackets. The
homogeneous extension of Q² is the quadratic form with eigenvalues
S², S², S² − b² about the axis e. Its unit ellipsoid is contained in
a cylinder of radius 1/S and half-length 1/√(S² − b²). This gives
the required angular decay directly with ordinary surface area.

§2.2, `eq:angular` (2.4). Main declarations `ellipsoid_in_cylinder`, `ellipsoid_three` and
`ellipsoid_four`.
-/

@[expose] public section

open MeasureTheory Metric

namespace BoltzmannBlowup

private theorem radial_sublevel {a b : ℝ} (ha : 0 < a) (h : (a * b) ^ 2 < 1) :
    b < 1 / a := by
  rw [lt_div_iff₀ ha, mul_comm b]
  linarith only [h, sq_nonneg (a * b - 1)]

/-- The open radial segment of length 1/Q lies inside the cylinder. -/
theorem ellipsoid_in_cylinder (e σ : sphere (0 : Vel) 1) {S b q r : ℝ}
    (hs : 0 < S) (hd : 0 < S ^ 2 - b ^ 2) (hp : 0 < q)
    (hq : q ^ 2 = S ^ 2 - b ^ 2 * (inner ℝ e.val σ.val) ^ 2)
    (hr : 0 < r) (hl : r < 1 / q) :
    ‖inner ℝ e.val (r • σ.val)‖ < 1 / Real.sqrt (S ^ 2 - b ^ 2) ∧
      ‖r • σ.val - (inner ℝ e.val (r • σ.val)) • e.val‖ < 1 / S := by
  have he : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
  have hu : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  have ht := (lt_div_iff₀ hp).mp hl
  have hsquare : (r * q) ^ 2 < 1 := by
    rw [sq]
    exact (mul_lt_mul_of_pos_right ht (mul_pos hr hp)).trans (by simpa only [one_mul] using ht)
  let A := Real.sqrt (S ^ 2 - b ^ 2) * ‖inner ℝ e.val (r • σ.val)‖
  let B := S * ‖r • σ.val - (inner ℝ e.val (r • σ.val)) • e.val‖
  have hid : A ^ 2 + B ^ 2 = (r * q) ^ 2 := by
    unfold A B
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.norm_eq_abs, sq_abs,
      transverse_sq _ _ he, real_inner_smul_right, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hr.le, hq]
    ring
  have hsum := hid.trans_lt hsquare
  exact ⟨radial_sublevel (Real.sqrt_pos.mpr hd)
      (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg B)) hsum),
    radial_sublevel hs (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg A)) hsum)⟩

/-- Cubic endpoint of the angular estimate with ordinary sphere area. -/
theorem ellipsoid_three (e : sphere (0 : Vel) 1) {S b : ℝ}
    (hs : 0 < S) (hd : 0 < S ^ 2 - b ^ 2)
    {Q : sphere (0 : Vel) 1 → ℝ} (hm : Measurable Q) (hp : ∀ σ, 0 < Q σ)
    (hq : ∀ σ, Q σ ^ 2 = S ^ 2 - b ^ 2 * (inner ℝ e.val σ.val) ^ 2) :
    Integrable (fun σ => (1 / Q σ) ^ 3) (volume : Measure Vel).toSphere ∧
      (∫ σ, (1 / Q σ) ^ 3 ∂(volume : Measure Vel).toSphere) ≤
        6 * Real.pi / (S ^ 2 * Real.sqrt (S ^ 2 - b ^ 2)) := by
  have hd' := Real.sqrt_pos.mpr hd
  have hv := cylinder_volume e (div_pos zero_lt_one hd') (div_pos zero_lt_one hs)
  have h := polar_integral_le (R := fun σ => 1 / Q σ) (by fun_prop)
    (fun σ => div_pos zero_lt_one (hp σ))
    (fun σ _ hr hl => ellipsoid_in_cylinder e σ hs hd (hp σ) (hq σ) hr hl)
    (by positivity) hv.le
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

/-- Quartic endpoint. The smallest eigenvalue bounds the remaining factor. -/
theorem ellipsoid_four (e : sphere (0 : Vel) 1) {S b : ℝ}
    (hs : 0 < S) (hd : 0 < S ^ 2 - b ^ 2)
    {Q : sphere (0 : Vel) 1 → ℝ} (hm : Measurable Q) (hp : ∀ σ, 0 < Q σ)
    (hq : ∀ σ, Q σ ^ 2 = S ^ 2 - b ^ 2 * (inner ℝ e.val σ.val) ^ 2) :
    Integrable (fun σ => (1 / Q σ) ^ 4) (volume : Measure Vel).toSphere ∧
      (∫ σ, (1 / Q σ) ^ 4 ∂(volume : Measure Vel).toSphere) ≤
        6 * Real.pi / (S ^ 2 * (S ^ 2 - b ^ 2)) := by
  have he : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
  have hd' := Real.sqrt_pos.mpr hd
  have hle (σ : sphere (0 : Vel) 1) :
      (1 / Q σ) ^ 4 ≤ (1 / Real.sqrt (S ^ 2 - b ^ 2)) * (1 / Q σ) ^ 3 := by
    have hu : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
    have hz : (inner ℝ e.val σ.val) ^ 2 ≤ 1 := by
      have ht := transverse_sq σ.val e.val he
      rw [hu] at ht
      linarith only [ht, sq_nonneg ‖σ.val - (inner ℝ e.val σ.val) • e.val‖]
    have hq' : Real.sqrt (S ^ 2 - b ^ 2) ≤ Q σ := by
      refine Real.sqrt_le_iff.mpr ⟨(hp σ).le, ?_⟩
      rw [hq]
      exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg b) hz) _
    rw [show (1 / Q σ) ^ 4 = 1 / Q σ * (1 / Q σ) ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hd' hq')
      (pow_nonneg (div_pos zero_lt_one (hp σ)).le _)
  obtain ⟨hi, h⟩ := ellipsoid_three e hs hd hm hp hq
  have hu := hi.const_mul (1 / Real.sqrt (S ^ 2 - b ^ 2))
  have hi₄ : Integrable (fun σ => (1 / Q σ) ^ 4) (volume : Measure Vel).toSphere := by
    have hm₄ : Measurable (fun σ => (1 / Q σ) ^ 4) := by fun_prop
    refine hu.mono' hm₄.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (div_pos zero_lt_one (hp σ)).le 4)]
    exact hle σ
  refine ⟨hi₄, (integral_mono hi₄ hu hle).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (div_pos zero_lt_one hd').le).trans ?_
  calc
    _ = 6 * Real.pi / (S ^ 2 * Real.sqrt (S ^ 2 - b ^ 2) ^ 2) := by ring
    _ ≤ _ := by rw [Real.sq_sqrt hd.le]

end BoltzmannBlowup
