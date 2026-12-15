module

public import BoltzmannBlowup.Conservation.Polar
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The reflection `ω ↦ e - 2(e·ω)ω` on the unit sphere (§4.3, `sec:trace`)

For a unit vector `e` the reflection `T ω = e - 2(e·ω)ω` of `e` in the
plane `ω^⊥` maps the sphere two-to-one onto itself, and the uniform measure
`dσ̄` is the image of `2|e·ω| dω̄`. We only need the resulting bound
`∫ G dσ̄ ≤ 2 ∫ G ∘ T dω̄`.

The proof extends `T` to the `1`-homogeneous map
`reflectionMap e y = |y| e - 2 (e·y)/|y| y` of the velocity space, which is
injective on the half-space `e·y > 0` and covers the complement of the line
`ℝ e`. Its Jacobian determinant is `-4 (e·ŷ)`, of modulus at most `4`, and
the map is even, so the half-space carries half of the integral. Polar
coordinates with the radial cut-off `|x| < 1` transfer the volume inequality
to the sphere.

Main declarations `reflection_toSphere_le`, `reflection_scattering_le` and
`reflection_freqLines`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The derivative of `reflectionMap e` at a point with unit direction `u`. -/
private def reflectionLin (e u : Vel) : Vel →L[ℝ] Vel :=
  (innerSL ℝ u).smulRight e - (2 : ℝ) • (innerSL ℝ e).smulRight u
    + (2 * ⟪e, u⟫) • (innerSL ℝ u).smulRight u - (2 * ⟪e, u⟫) • ContinuousLinearMap.id ℝ Vel

/-- The Jacobian determinant of the homogeneous reflection map is `-4 (e·u)`. -/
private theorem reflectionLin_det {e u : Vel} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    (reflectionLin e u).det = -4 * ⟪e, u⟫ := by
  have hc : ⟪e, u⟫ = e 0 * u 0 + e 1 * u 1 + e 2 * u 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hE : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq e
    rw [he, Fin.sum_univ_three] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hU : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [hu, Fin.sum_univ_three] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, reflectionLin, EuclideanSpace.inner_single_right, hc]
  linear_combination (8*(e 0)*(u 0)^5 + 8*(e 0)*(u 0)^3*(u 1)^2 + 8*(e 0)*(u 0)^3*(u 2)^2 - 12*(e 0)*(u 0)^3 - 4*(e 0)*(u 0)*(u 1)^2 - 4*(e 0)*(u 0)*(u 2)^2 + 24*(e 1)*(u 0)^4*(u 1) + 24*(e 1)*(u 0)^2*(u 1)^3 + 24*(e 1)*(u 0)^2*(u 1)*(u 2)^2 - 28*(e 1)*(u 0)^2*(u 1) - 4*(e 1)*(u 1)^3 - 4*(e 1)*(u 1)*(u 2)^2 + 24*(e 2)*(u 0)^4*(u 2) + 24*(e 2)*(u 0)^2*(u 1)^2*(u 2) + 24*(e 2)*(u 0)^2*(u 2)^3 - 28*(e 2)*(u 0)^2*(u 2) - 4*(e 2)*(u 1)^2*(u 2) - 4*(e 2)*(u 2)^3) * hE + (-8*(e 0)*(e 1)^2*(u 0)^3 + 24*(e 0)*(e 1)^2*(u 0)*(u 1)^2 + 48*(e 0)*(e 1)*(e 2)*(u 0)*(u 1)*(u 2) - 8*(e 0)*(e 2)^2*(u 0)^3 + 24*(e 0)*(e 2)^2*(u 0)*(u 2)^2 + 8*(e 0)*(u 0)^3 - 4*(e 0)*(u 0) - 24*(e 1)^3*(u 0)^2*(u 1) + 8*(e 1)^3*(u 1)^3 - 24*(e 1)^2*(e 2)*(u 0)^2*(u 2) + 24*(e 1)^2*(e 2)*(u 1)^2*(u 2) - 24*(e 1)*(e 2)^2*(u 0)^2*(u 1) + 24*(e 1)*(e 2)^2*(u 1)*(u 2)^2 + 24*(e 1)*(u 0)^2*(u 1) - 4*(e 1)*(u 1) - 24*(e 2)^3*(u 0)^2*(u 2) + 8*(e 2)^3*(u 2)^3 + 24*(e 2)*(u 0)^2*(u 2) - 4*(e 2)*(u 2)) * hU

/-- The `1`-homogeneous extension `y ↦ |y| (e - 2 (e·ŷ) ŷ)` of the reflection. -/
private def reflectionMap (e y : Vel) : Vel := ‖y‖ • e - (2 * ⟪e, y⟫ * ‖y‖⁻¹) • y

/-- The reflection `ω ↦ e - 2 (e·ω) ω` of `e` in the plane `ω^⊥`. -/
private def reflectionRefl (e ω : Vel) : Vel := e - (2 * ⟪e, ω⟫) • ω

private theorem reflectionMap_measurable (e : Vel) : Measurable (reflectionMap e) := by
  unfold reflectionMap; fun_prop

private theorem reflectionMap_deriv (e : Vel) {y : Vel} (hy : y ≠ 0) :
    HasFDerivAt (reflectionMap e) (reflectionLin e (‖y‖⁻¹ • y)) y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hN : HasFDerivAt (fun z : Vel => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext v
    simp
    field_simp
  have hI : HasFDerivAt (fun z : Vel => ‖z‖⁻¹) (-(‖y‖ ^ 2)⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)) y := by
    have h := (hasDerivAt_inv hn).comp_hasFDerivAt y hN
    convert h using 1
    ext v
    simp
  have hk : HasFDerivAt (fun z : Vel => 2 * ⟪e, z⟫ * ‖z‖⁻¹)
      ((2 * ⟪e, y⟫) • (-(‖y‖ ^ 2)⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)) + ‖y‖⁻¹ • (2 : ℝ) • innerSL ℝ e) y := by
    have h := (((innerSL ℝ e).hasFDerivAt (x := y)).const_mul (2 : ℝ)).mul hI
    convert h using 1
    · funext z; simp
    · simp
  have h := (hN.smul_const e).sub (hk.smul (hasFDerivAt_id y))
  convert h using 1
  · funext z; simp [reflectionMap]
  ext v i
  simp [reflectionLin, inner_smul_right]
  field_simp
  ring

private theorem reflectionMap_neg (e y : Vel) : reflectionMap e (-y) = reflectionMap e y := by
  simp [reflectionMap, inner_neg_right]

private theorem reflectionRefl_norm {e ω : Vel} (he : ‖e‖ = 1) (hω : ‖ω‖ = 1) : ‖reflectionRefl e ω‖ = 1 := by
  have h : ‖reflectionRefl e ω‖ ^ 2 = 1 := by
    rw [reflectionRefl, norm_sub_sq_real, norm_smul, real_inner_smul_right, he, hω, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  nlinarith [norm_nonneg (reflectionRefl e ω)]

private theorem reflectionMap_smul {e ω : Vel} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 < r) :
    reflectionMap e (r • ω) = r • reflectionRefl e ω := by
  have hn : ‖r • ω‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
  have hc : 2 * (r * ⟪e, ω⟫) * r⁻¹ = 2 * ⟪e, ω⟫ := by field_simp
  rw [reflectionMap, hn, real_inner_smul_right, hc, reflectionRefl, smul_sub, smul_smul, smul_smul,
    mul_comm r]

private theorem reflectionMap_norm {e : Vel} (he : ‖e‖ = 1) (y : Vel) : ‖reflectionMap e y‖ = ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [reflectionMap]
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hy' : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  conv_lhs => rw [hy']
  rw [reflectionMap_smul hu hn, norm_smul, reflectionRefl_norm he hu, mul_one, Real.norm_of_nonneg hn.le]

private theorem reflectionMap_inner {e : Vel} (he : ‖e‖ = 1) (y : Vel) :
    ⟪e, reflectionMap e y⟫ = ‖y‖ - 2 * ⟪e, y⟫ ^ 2 * ‖y‖⁻¹ := by
  rw [reflectionMap, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

private theorem reflectionMap_injOn {e : Vel} (he : ‖e‖ = 1) : InjOn (reflectionMap e) {y | 0 < ⟪e, y⟫} := by
  intro y₁ h₁ y₂ h₂ h
  simp only [mem_ofPred_eq] at h₁ h₂
  have hne (y : Vel) (hy : 0 < ⟪e, y⟫) : ‖y‖ ≠ 0 := by
    intro h0
    rw [norm_eq_zero.mp h0, inner_zero_right] at hy
    exact lt_irrefl _ hy
  have hr : ‖y₁‖ = ‖y₂‖ := by rw [← reflectionMap_norm he y₁, ← reflectionMap_norm he y₂, h]
  have hi := congrArg (fun x => ⟪e, x⟫) h
  simp only [reflectionMap_inner he, hr] at hi
  have hsq : ⟪e, y₁⟫ ^ 2 = ⟪e, y₂⟫ ^ 2 := by
    have h2 := hne y₂ h₂
    field_simp at hi
    linarith
  have ha : ⟪e, y₁⟫ = ⟪e, y₂⟫ := (sq_eq_sq₀ h₁.le h₂.le).mp hsq
  have hc : (2 * ⟪e, y₁⟫ * ‖y₁‖⁻¹) ≠ 0 := by
    have := hne y₁ h₁
    positivity
  rw [reflectionMap, reflectionMap, ← hr, ← ha, sub_right_inj] at h
  exact smul_right_injective Vel hc h

private theorem reflectionMap_image {e x : Vel} (he : ‖e‖ = 1) (hx : x ∉ ℝ ∙ e) :
    x ∈ reflectionMap e '' {y | 0 < ⟪e, y⟫} := by
  set w := ‖x‖ • e - x with hwdef
  have hw : w ≠ 0 := by
    intro h
    apply hx
    exact Submodule.mem_span_singleton.mpr ⟨‖x‖, (sub_eq_zero.mp h)⟩
  have hw2 : ‖w‖ ^ 2 = 2 * ‖x‖ * ⟪e, w⟫ := by
    rw [hwdef, norm_sub_sq_real, norm_smul, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he, Real.norm_of_nonneg (norm_nonneg x)]
    ring
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h] at hw2; nlinarith
  have hew : 0 < ⟪e, w⟫ := by nlinarith
  set s := ‖x‖ / ‖w‖ with hs
  have hs0 : 0 < s := div_pos hx0 hwpos
  have hey : ⟪e, s • w⟫ = s * ⟪e, w⟫ := real_inner_smul_right _ _ _
  have hny : ‖s • w‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hwpos.ne']
  refine ⟨s • w, ?_, ?_⟩
  · simp only [mem_ofPred_eq, hey]; positivity
  · have hcoef : 2 * (s * ⟪e, w⟫) * ‖x‖⁻¹ * s = 1 := by
      rw [hs]
      field_simp
      linear_combination (-1 : ℝ) * hw2
    rw [reflectionMap, hey, hny, smul_smul, hcoef, one_smul, hwdef]
    abel

private theorem reflectionMap_full {e : Vel} (he : ‖e‖ = 1) :
    ∀ᵐ x, x ∈ reflectionMap e '' {y | 0 < ⟪e, y⟫} := by
  have hs : ℝ ∙ e ≠ ⊤ := by
    intro h
    have he' : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    have hdim := finrank_span_singleton (K := ℝ) he'
    rw [h] at hdim
    simp [Vel] at hdim
  have hx : ∀ᵐ x, x ∉ ℝ ∙ e := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume (ℝ ∙ e) hs
  exact hx.mono fun x => reflectionMap_image he

/-- An even function has at most half of its integral on the half-space `e·y > 0`. -/
private theorem reflection_half {e : Vel} {h : Vel → ℝ≥0∞} (hh : ∀ y, h (-y) = h y) :
    2 * ∫⁻ y in {y | 0 < ⟪e, y⟫}, h y ≤ ∫⁻ y, h y := by
  have hU : MeasurableSet {y : Vel | 0 < ⟪e, y⟫} := measurableSet_lt measurable_const (by fun_prop)
  rw [← lintegral_indicator hU, two_mul]
  set k := {y : Vel | 0 < ⟪e, y⟫}.indicator h
  calc _ = (∫⁻ y, k y) + ∫⁻ y, k (-y) := by rw [lintegral_neg_eq_self]
    _ ≤ ∫⁻ y, (k y + k (-y)) := le_lintegral_add k (fun y => k (-y))
    _ ≤ ∫⁻ y, h y := by
      refine lintegral_mono fun y => ?_
      by_cases hy : 0 < ⟪e, y⟫
      · have hy' : ¬ ⟪e, y⟫ < 0 := by linarith
        simp [k, hy, hy']
      · simp only [k, indicator, mem_ofPred_eq, hy, ite_false, zero_add]
        split_ifs
        · exact (hh y).le
        · positivity

/-- The volume inequality `∫ Ψ ≤ 2 ∫ Ψ ∘ reflectionMap e`. -/
private theorem reflection_volume_le {e : Vel} (he : ‖e‖ = 1) (Ψ : Vel → ℝ≥0∞) :
    ∫⁻ x, Ψ x ≤ 2 * ∫⁻ y, Ψ (reflectionMap e y) := by
  have hU : MeasurableSet {y : Vel | 0 < ⟪e, y⟫} := measurableSet_lt measurable_const (by fun_prop)
  have hne (y : Vel) (hy : y ∈ {y : Vel | 0 < ⟪e, y⟫}) : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU
    (f' := fun y => reflectionLin e (‖y‖⁻¹ • y))
    (fun y hy => (reflectionMap_deriv e (hne y hy)).hasFDerivWithinAt) (reflectionMap_injOn he) Ψ
  rw [Measure.restrict_eq_self_of_ae_mem (reflectionMap_full he)] at h
  have hdet (y : Vel) (hy : y ∈ {y : Vel | 0 < ⟪e, y⟫}) :
      ENNReal.ofReal |(reflectionLin e (‖y‖⁻¹ • y)).det| ≤ 4 := by
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr (hne y hy)
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    rw [reflectionLin_det he hu, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
    have hc : |⟪e, ‖y‖⁻¹ • y⟫| ≤ 1 := by
      have := abs_real_inner_le_norm e (‖y‖⁻¹ • y)
      rwa [he, hu, one_mul] at this
    calc ENNReal.ofReal (4 * |⟪e, ‖y‖⁻¹ • y⟫|) ≤ ENNReal.ofReal 4 :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 4 := by norm_num
  calc ∫⁻ x, Ψ x = ∫⁻ y in {y : Vel | 0 < ⟪e, y⟫},
        ENNReal.ofReal |(reflectionLin e (‖y‖⁻¹ • y)).det| * Ψ (reflectionMap e y) := h
    _ ≤ ∫⁻ y in {y : Vel | 0 < ⟪e, y⟫}, 4 * Ψ (reflectionMap e y) :=
        setLIntegral_mono' hU fun y hy => mul_le_mul_left (hdet y hy) _
    _ = 2 * (2 * ∫⁻ y in {y : Vel | 0 < ⟪e, y⟫}, Ψ (reflectionMap e y)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc]; norm_num
    _ ≤ 2 * ∫⁻ y, Ψ (reflectionMap e y) :=
        mul_le_mul_right (reflection_half fun y => by rw [reflectionMap_neg]) _

/-- Polar coordinates for a test function supported in the unit ball. -/
private theorem reflection_polar {K : Vel → ℝ≥0∞} (hK : Measurable K) {g : Vel → ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → ∀ ω : Vel, ‖ω‖ = 1 → K (r • ω) = if r < 1 then g ω else 0) :
    ∫⁻ x, K x = ENNReal.ofReal (1 / 3) * ∫⁻ ω, g ω.val ∂(volume : Measure Vel).toSphere := by
  let one : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr zero_lt_one⟩
  let J := ∫⁻ ω, g ω.val ∂(volume : Measure Vel).toSphere
  have htest (r : Ioi (0 : ℝ)) :
      (∫⁻ ω, K (r.val • ω.val) ∂(volume : Measure Vel).toSphere) =
        (Iio one).indicator (fun _ => J) r := by
    have hω (ω : sphere (0 : Vel) 1) : ‖ω.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using ω.property
    have hc : (∫⁻ ω, K (r.val • ω.val) ∂(volume : Measure Vel).toSphere) =
        ∫⁻ ω, (if r.val < 1 then g ω.val else 0) ∂(volume : Measure Vel).toSphere :=
      lintegral_congr fun ω : sphere (0 : Vel) 1 => h r.val (mem_Ioi.mp r.2) ω.val (hω ω)
    rw [hc]
    by_cases hr : r.val < 1
    · rw [indicator_of_mem (show r ∈ Iio one from hr)]
      simp only [hr, ite_true, J]
    · rw [indicator_of_notMem (show r ∉ Iio one from hr)]
      simp only [hr, ite_false, lintegral_zero]
  rw [velocity_lintegral_polar hK, lintegral_congr htest, lintegral_indicator measurableSet_Iio,
    setLIntegral_const, Measure.volumeIoiPow_apply_Iio, mul_comm J]
  norm_num [one, J]

/-- The reflection `σ = e - 2(e·ω)ω` pushes twice the surface measure above
the surface measure. -/
private theorem reflection_toSphere_le {e : Vel} (he : ‖e‖ = 1) {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ σ, G σ.val ∂(volume : Measure Vel).toSphere ≤
      2 * ∫⁻ ω, G (e - (2 * ⟪e, ω.val⟫) • ω.val) ∂(volume : Measure Vel).toSphere := by
  let K : Vel → ℝ≥0∞ := fun x => if ‖x‖ < 1 then G (‖x‖⁻¹ • x) else 0
  have hK : Measurable K :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (hG.comp (by fun_prop))
      measurable_const
  have hrad (r : ℝ) (hr : 0 < r) (σ : Vel) (hσ : ‖σ‖ = 1) :
      K (r • σ) = if r < 1 then G σ else 0 := by
    have hn : ‖r • σ‖ = r := by rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg hr.le]
    simp only [K, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h1 := reflection_polar hK (g := G) hrad
  have h2 := reflection_polar (hK.comp (reflectionMap_measurable e)) (g := fun ω => G (reflectionRefl e ω))
    fun r hr ω hω => by
      simp only [Function.comp_apply, reflectionMap_smul hω hr]
      exact hrad r hr _ (reflectionRefl_norm he hω)
  have hmain := reflection_volume_le he K
  simp only [Function.comp_def] at h2
  rw [h1, h2, mul_left_comm] at hmain
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).mp hmain

/-- The bound of `reflection_toSphere_le` for the normalised angular measure. -/
theorem reflection_scattering_le {e : Vel} (he : ‖e‖ = 1) {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ σ, G σ.val ∂scattering ≤ 2 * ∫⁻ ω, G (e - (2 * ⟪e, ω.val⟫) • ω.val) ∂scattering := by
  rw [scattering, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_left_comm]
  exact mul_le_mul_right (reflection_toSphere_le he hG) _

/-- The outgoing velocities at `σ = η̂ - 2(η̂·ω)ω` are the projections of `η`. -/
private theorem reflection_post (η ω : Vel) (hη : η ≠ 0) :
    postV η 0 (reflectionRefl (‖η‖⁻¹ • η) ω) = η - ⟪η, ω⟫ • ω ∧
      postW η 0 (reflectionRefl (‖η‖⁻¹ • η) ω) = ⟪η, ω⟫ • ω := by
  have hn : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
  have h : ‖η‖ • reflectionRefl (‖η‖⁻¹ • η) ω = η - (2 * ⟪η, ω⟫) • ω := by
    rw [reflectionRefl, smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul, smul_smul,
      real_inner_smul_left]
    congr 2
    field_simp
  constructor
  · rw [postV, sub_zero, add_zero, h]; module
  · rw [postW, sub_zero, add_zero, h]; module

/-- The angular average of Bobylev's gain is bounded by twice the average
over the projections `η - (η·ω)ω`, `(η·ω)ω`. -/
theorem reflection_freqLines (η : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ σ, F (postV η 0 σ.val) (postW η 0 σ.val) ∂scattering ≤
      2 * ∫⁻ ω, F (η - ⟪η, ω.val⟫ • ω.val) (⟪η, ω.val⟫ • ω.val) ∂scattering := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp only [postV, postW, add_zero, sub_self, norm_zero, zero_smul, smul_zero,
      inner_zero_left]
    exact le_mul_of_one_le_left (by simp) one_le_two
  have he : ‖‖η‖⁻¹ • η‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  have hG : Measurable (fun σ : Vel => F (postV η 0 σ) (postW η 0 σ)) :=
    hF.comp (f := fun σ : Vel => (postV η 0 σ, postW η 0 σ)) (by unfold postV postW; fun_prop)
  refine (reflection_scattering_le he hG).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun ω => ?_
  have h := reflection_post η ω.val hη
  simp only [reflectionRefl] at h
  rw [h.1, h.2]

end BoltzmannBlowup.Torus
