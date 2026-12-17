module

public import BoltzmannSoft.Plane.Angular.Geometry
public import BoltzmannSoft.Plane.Mild.Radial
public import BoltzmannSoft.Plane.Mild.Measurable

/-!
# Integrating out the angular majorant

Remark 4 on dimension two. In the planar version of §2.5, `eq:gain` (2.9),
`gain_bound` reduces the gain to a single integral over the relative velocity. The
Gaussian estimate uses the sum of the two exponents. It is uniform in x, even
outside the unit ball. Angular normalisation and the cap factor are used before
any radial integration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane.AngularGain

/-- Radial weight at positive distance τ from time one. -/
def radial (k : Kernel) (τ : ℝ) (u : Vel) : ℝ :=
  ‖u‖ ^ k.γ * profile k u * Real.exp (-(1 / 8) * τ ^ 2 * ‖u‖ ^ 2)

/-- The radial majorant is nonnegative. -/
theorem radial_nonneg (k : Kernel) (τ : ℝ) (u : Vel) : 0 ≤ radial k τ u :=
  mul_nonneg (mul_nonneg (speed_nonneg k u) (profile_pos k u).le) (Real.exp_pos _).le

/-- Dropping the Gaussian and profile leaves only the relative speed factor. -/
theorem radial_le_speed (k : Kernel) (τ : ℝ) (u : Vel) : radial k τ u ≤ ‖u‖ ^ k.γ := by
  have he : Real.exp (-(1 / 8) * τ ^ 2 * ‖u‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
  refine (mul_le_of_le_one_right (mul_nonneg (speed_nonneg k u) (profile_pos k u).le)
    he).trans ?_
  exact mul_le_of_le_one_right (speed_nonneg k u) (profile_le_one k u)

private theorem gaussian_pair {τ t : ℝ} (ht : 0 ≤ τ) (hs : τ / 2 ≤ 1 - t)
    (x v w : Vel) :
    Real.exp (-‖focusY t x v‖ ^ 2) * Real.exp (-‖focusY t x w‖ ^ 2) ≤
      Real.exp (-(1 / 8) * τ ^ 2 * ‖v - w‖ ^ 2) := by
  let y := focusY t x v
  let z := focusY t x w
  have h : ‖y - z‖ ^ 2 = (1 - t) ^ 2 * ‖v - w‖ ^ 2 := by
    unfold y z focusY
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ τ / 2) hs 2) (sq_nonneg ‖v - w‖)
  rw [← Real.exp_add, Real.exp_le_exp]
  change -‖y‖ ^ 2 + -‖z‖ ^ 2 ≤ _
  linarith only [h, h', parallelogram_law_with_norm ℝ y z, sq_nonneg ‖y + z‖]

private theorem radial_cap_measurable (k : Kernel) (τ : ℝ) :
    Measurable (fun z : CollisionSpace => radial k τ z.1 * weightedCap k z.1 z.2) := by
  have h : Measurable (radial k τ) :=
    ((speed_measurable k).mul (profile_contDiff k).continuous.measurable).mul (by fun_prop)
  refine (h.comp measurable_fst).mul ((measurable_angularWeight k).mul ?_)
  unfold cap cosine
  fun_prop

private theorem radial_cap_nonneg (k : Kernel) (τ : ℝ) (u : Vel) (σ : Dir) :
    0 ≤ radial k τ u * weightedCap k u σ :=
  mul_nonneg (radial_nonneg _ _ _) (mul_nonneg (angularWeight_nonneg _ _ _) (cap_nonneg _ _ _))

/-- Integrating the weighted cap gives the radial mean and transfers
any integrable radial bound to the full collision measure. -/
theorem radial_cap_integral (k : Kernel) (τ : ℝ) {H : Vel → ℝ}
    (hi : Integrable H) (hH : ∀ u : Vel, radial k τ u * mean k ‖u‖ ≤ H u) :
    Integrable (fun z : CollisionSpace => radial k τ z.1 * weightedCap k z.1 z.2)
      collisionMeasure ∧
    (∫ z : CollisionSpace, radial k τ z.1 * weightedCap k z.1 z.2 ∂collisionMeasure) ≤
      ∫ u, H u := by
  let F : CollisionSpace → ℝ := fun z => radial k τ z.1 * weightedCap k z.1 z.2
  have hm : AEStronglyMeasurable F ((volume : Measure Vel).prod scattering) :=
    (radial_cap_measurable k τ).aestronglyMeasurable
  have he : (fun u : Vel => ∫ σ, F (u, σ) ∂scattering) ≤ᵐ[volume] H := by
    filter_upwards [volume.ae_ne (0 : Vel)] with u hu
    dsimp only [F]
    rw [integral_const_mul, integral_weightedCap k hu]
    exact hH u
  have hn (z : CollisionSpace) : ‖F z‖ = F z :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (radial_cap_nonneg _ _ _ _))
  have hprod : Integrable F ((volume : Measure Vel).prod scattering) := by
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (fun u =>
      (weightedCap_integrable k u).const_mul (radial k τ u)), ?_⟩
    refine hi.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [he] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [hn] using hu
  refine ⟨hprod, ?_⟩
  change (∫ z, F z ∂(volume : Measure Vel).prod scattering) ≤ _
  rw [integral_prod F hprod]
  exact integral_mono_ae hprod.integral_prod_left hi he

private theorem gain_pointwise {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f)
    {τ t : ℝ} (ht : 0 ≤ τ) (hs : τ / 2 ≤ 1 - t) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1)
    (u : Vel) (σ : Dir) :
    ‖collisionWeight k u σ *
      (f t x (postV v (v-u) σ.val) * f t x (postW v (v-u) σ.val))‖ ≤
      D ^ 2 * factor k * (radial k τ u * weightedCap k u σ) := by
  let y := postV v (v-u) σ.val
  let z := postW v (v-u) σ.val
  have hσ : ‖σ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hp := profile_product k hv (v-u) σ
  have hg := gaussian_pair ht hs x v (v-u)
  rw [sub_sub_cancel] at hp hg
  have h := mul_le_mul (hf.le t x y) (hf.le t x z) (hf.nonneg t x z)
    ((hf.nonneg t x y).trans (hf.le t x y))
  rw [mul_mul_mul_comm D _ D, ← sq, envelope, envelope,
    mul_mul_mul_comm (profile k y), gaussian_invariant _ _ _ _ _ hσ] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (collisionWeight_nonneg _ _ _)
    (mul_nonneg (hf.nonneg _ _ _) (hf.nonneg _ _ _)))]
  have hG := mul_le_mul hp hg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    ((mul_nonneg (profile_pos _ _).le (profile_pos _ _).le).trans hp)
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg D)))
    (collisionWeight_nonneg k u σ)).trans_eq ?_
  unfold collisionWeight radial weightedCap
  ring

/-- A majorant after averaging over σ suffices to control the genuine
gain, with no pointwise boundedness assumption on b. -/
theorem gain_bound {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f)
    {τ t : ℝ} (ht : 0 ≤ τ) (hs : τ / 2 ≤ 1 - t) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1)
    {H : Vel → ℝ} (hi : Integrable H) (hH : ∀ u : Vel, radial k τ u * mean k ‖u‖ ≤ H u) :
    |gain k f f t x v| ≤ D ^ 2 * factor k * ∫ u, H u := by
  obtain ⟨hF, hI⟩ := radial_cap_integral k τ hi hH
  rw [gain_relative, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hF.const_mul (D ^ 2 * factor k))
    (ae_of_all _ fun z => gain_pointwise hf ht hs x hv z.1 z.2)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hI (mul_nonneg (sq_nonneg D) (factor_pos k).le)

end BoltzmannSoft.Plane.AngularGain
