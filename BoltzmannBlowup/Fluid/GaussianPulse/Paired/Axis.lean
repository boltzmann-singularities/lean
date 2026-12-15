module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Weight

/-!
# Axial cancellation at the full flight scale

The proof in §3.3 (`eq:free`) compares opposite velocities along one
segment. When the flight is long compared with the observation point,
the algebraic decay of the axial derivative improves its length scale
from $B$ to $B+sK$ throughout the segment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse Lift

/-- The even axial function at its own length scale. -/
def line (n : ℕ) (a : ℝ) : ℝ :=
  factor (radius n * axialScale n) (a / axialScale n)

/-- The axial function is smooth. -/
theorem line_smooth (n : ℕ) : ContDiff ℝ ∞ (line n) :=
  (factor_smooth _).comp (contDiff_id.div_const _)

/-- The derivative estimate on the entire axis. -/
theorem line_slope (n : ℕ) (a : ℝ) :
    ‖fderiv ℝ (line n) a‖ ≤ 26 / (axialScale n * (1 + (a / axialScale n)^2)) := by
  have h := axialScale_pos n
  let g : ℝ → ℝ := fun t => (axialScale n)⁻¹ • t
  have hg := (hasFDerivAt_id (𝕜 := ℝ) a).const_smul (axialScale n)⁻¹
  let f : ℝ → ℝ := factor (radius n * axialScale n)
  have hf : ContDiff ℝ ∞ f := factor_smooth _
  have hd := factor_slope (mul_nonneg (radius_pos n).le h.le)
    (radius_mul_axialScale n) (g a)
  have he : line n = f ∘ g := by
    funext x
    simp only [line, Function.comp_apply, f, g, smul_eq_mul, div_eq_inv_mul]
  rw [he, (((hf.differentiable (by simp)) (g a)).hasFDerivAt.comp a hg).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_)
  rw [show g a = a / axialScale n by rw [div_eq_inv_mul]; rfl, Real.norm_eq_abs, sq_abs,
    norm_smul_of_nonneg (by positivity), ContinuousLinearMap.norm_id, mul_one]
  have hp : 1 + (a / axialScale n)^2 ≤ (1 + (a / axialScale n)^2)^12 :=
    le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp) (by norm_num : (0:ℝ) ≤ 26))
    (by positivity : 0 ≤ (axialScale n)⁻¹)).trans_eq ?_
  field_simp

private theorem crude (n : ℕ) (a : ℝ) : ‖fderiv ℝ (line n) a‖ ≤ 26 := by
  refine (line_slope n a).trans (div_le_self (by norm_num) ?_)
  exact one_le_mul_of_one_le_of_one_le (one_le_axialScale n)
    (le_add_of_nonneg_right (sq_nonneg _))

private theorem far {n : ℕ} {a R L : ℝ} (hL : 0 ≤ L)
    (h : L/2 - R ≤ a) (hR : 4*R ≤ axialScale n + L) :
    ‖fderiv ℝ (line n) a‖ ≤ 104 / (axialScale n + L) := by
  have hB := axialScale_pos n
  have hu : axialScale n + L ≤ 2 * (axialScale n + 2*a) := by linarith only [h,hR]
  have hv : axialScale n + 2*a ≤ 2 * (axialScale n * (1 + (a / axialScale n)^2)) := by
    field_simp
    nlinarith only [sq_nonneg (axialScale n - a), sq_nonneg a]
  refine (line_slope _ _).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  linarith only [hu,hv]

/-- A common small factor in the difference and the derivative. -/
def gain (n : ℕ) (L R : ℝ) : ℝ := min 1 (R / (axialScale n + L))

/-- Both terms of the minimum are positive. -/
theorem gain_pos (n : ℕ) {L R : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ R) : 0 < gain n L R := by
  have := axialScale_pos n
  unfold gain
  positivity

/-- At either endpoint of the axial segment the same gain controls the derivative. -/
theorem line_endpoint (n : ℕ) {L R a : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ R)
    (ha : L/2 - R ≤ a) : ‖fderiv ℝ (line n) a‖ ≤ 104 * gain n L R := by
  have hB := axialScale_pos n
  rw [gain, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 104), le_min_iff, mul_one]
  refine ⟨(crude _ _).trans (by norm_num), ?_⟩
  rw [← mul_div_assoc]
  rcases le_total (4*R) (axialScale n + L) with h | h
  · exact (far hL ha h).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) hR) (by positivity))
  exact (crude _ _).trans ((le_div_iff₀ (by positivity)).mpr (by linarith only [h]))

/-- Cancellation in the scalar difference, using the whole axial segment. -/
theorem line_difference (n : ℕ) {L R m a : ℝ} (hL : 0 ≤ L) (hm : L/2 ≤ m)
    (ha : |a| ≤ R) :
    |line n (m+a) - line n (m-a)| ≤ 208 * gain n L R := by
  have hB := axialScale_pos n
  have hc : |line n (m+a) - line n (m-a)| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (factor_abs_le_one _ _)
      (factor_abs_le_one _ _)).trans (by norm_num))
  rw [gain, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 208), le_min_iff, mul_one]
  refine ⟨hc.trans (by norm_num), ?_⟩
  rw [← mul_div_assoc]
  rcases le_total (4*R) (axialScale n + L) with h | h
  · rw [← Real.norm_eq_abs]
    refine (Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => (line_smooth n).differentiable (by simp) t)
      (fun t ht => far hL ?_ h) (convex_Ici (L/2 - R)) ?_ ?_).trans ?_
    · exact ht
    · exact show L/2 - R ≤ m-a by linarith only [hm, (abs_le.mp ha).2]
    · exact show L/2 - R ≤ m+a by linarith only [hm, (abs_le.mp ha).1]
    rw [show m+a-(m-a) = 2*a by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ 104 / (axialScale n + L))).trans_eq (by ring)
  exact hc.trans ((le_div_iff₀ (by positivity)).mpr
    (by linarith only [h, (abs_nonneg a).trans ha]))

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
