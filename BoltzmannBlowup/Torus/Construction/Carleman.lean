module

public import BoltzmannBlowup.Torus.Defs
public import BoltzmannBlowup.Collision.RadialChange
public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Conservation.Polar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Carleman's representation

`eq:carl` (2.5) in §2.3. For the constant kernel the gain is an integral
over the first outgoing offset `z = v' - v` and the second outgoing offset
`y = w' - v` on the plane `z^⊥`, with its own Lebesgue measure.

The proof exchanges the two outgoing velocities with the antipodal map and
applies the fixed-direction change of variables `lintegral_postW_fixed`.
For a fixed outgoing offset `y` it remains to push the scattering direction
from the open hemisphere `⟪σ,y⟫ < 0` to the plane `y^⊥` by the central
(gnomonic) projection `σ ↦ y + ρσ`. We spread the sphere over the unit ball,
use orthogonal coordinates `x = t e + p` along `e = y/|y|` and rescale the
plane variable `p = |t| q`; the remaining integral in `t` is elementary.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The sphere spread over the unit ball: the normalised angular measure is
`3/(4π)` times Lebesgue measure on the ball, pulled back by `x ↦ x/|x|`. -/
private theorem lintegral_ball_sphere {g : Vel → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Vel, if ‖x‖ < 1 then g (‖x‖⁻¹ • x) else 0) =
      ENNReal.ofReal (4 * Real.pi / 3) * ∫⁻ σ, g σ.val ∂scattering := by
  let one : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let μ := (volume : Measure Vel).toSphere
  let J := ∫⁻ σ, g σ.val ∂μ
  have hB : Measurable (fun x : Vel => if ‖x‖ < 1 then g (‖x‖⁻¹ • x) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (hg.comp (by fun_prop))
      measurable_const
  have htest (r : Ioi (0 : ℝ)) :
      (∫⁻ σ, (if ‖r.val • σ.val‖ < 1 then g (‖r.val • σ.val‖⁻¹ • (r.val • σ.val)) else 0) ∂μ) =
        (Iio one).indicator (fun _ => J) r := by
    have hr : 0 < r.val := r.property
    have he (σ : sphere (0 : Vel) 1) : ‖r.val • σ.val‖ = r.val := by
      have hσ : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
      rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg hr.le]
    by_cases h : r.val < 1
    · rw [indicator_of_mem (show r ∈ Iio one from h)]
      simp only [he, h, ite_true, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, J]
    · rw [indicator_of_notMem (show r ∉ Iio one from h)]
      simp only [he, h, ite_false, lintegral_zero]
  have hμ : J = ENNReal.ofReal (4 * Real.pi) * ∫⁻ σ, g σ.val ∂scattering := by
    rw [scattering, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  rw [velocity_lintegral_polar hB]
  refine (lintegral_congr htest).trans ?_
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.volumeIoiPow_apply_Iio,
    hμ, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  norm_num [one]
  ring

/-- Orthogonal coordinates `x = t e + p` along the unit axis `e = y/|y|`. -/
private theorem lintegral_frame {y : Vel} (hy : y ≠ 0) {f : Vel → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Vel, f x) =
      ∫⁻ t : ℝ, ∫⁻ p : (Submodule.span ℝ {y})ᗮ, f (t • (‖y‖⁻¹ • y) + (p : Vel)) := by
  let K := Submodule.span ℝ {y}
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  have hK : (ℝ ∙ (‖y‖⁻¹ • y)) = K :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero ha.ne')) y
  let l : ℝ ≃ₗᵢ[ℝ] K :=
    (LinearIsometryEquiv.toSpanUnitSingleton _ he).trans (LinearIsometryEquiv.ofEq _ _ hK)
  let L : Vel ≃ᵐ K × Kᗮ := K.orthogonalDecomposition.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (K × Kᗮ)).symm
  have hL : MeasurePreserving L volume volume :=
    K.orthogonalDecomposition.measurePreserving.trans (WithLp.volume_preserving_ofLp K Kᗮ)
  have hLs (q : K × Kᗮ) : L.symm q = (q.1 : Vel) + q.2 := by
    simp [L]
  have hf' : Measurable (fun q : K × Kᗮ => f ((q.1 : Vel) + q.2)) :=
    hf.comp (show Measurable (fun q : K × Kᗮ => (q.1 : Vel) + q.2) by fun_prop)
  have h := hL.symm.lintegral_comp hf
  simp only [hLs] at h
  rw [← h, Measure.volume_eq_prod, lintegral_prod _ hf'.aemeasurable,
    ← l.measurePreserving.lintegral_comp (hf'.lintegral_prod_right' (ν := volume))]
  rfl

/-- Dilation of the plane `y^⊥`, which has dimension two. -/
private theorem lintegral_plane_smul {y : Vel} (hy : y ≠ 0)
    {f : (Submodule.span ℝ {y})ᗮ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : c ≠ 0) :
    (∫⁻ p, f p) = ENNReal.ofReal (c ^ 2) * ∫⁻ q, f (c • q) := by
  have _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  have hd : Module.finrank ℝ (Submodule.span ℝ {y})ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton hy
  have h := lintegral_map hf (measurable_const_smul c) (μ := volume)
  rw [Measure.map_addHaar_smul _ hc, hd, lintegral_smul_measure, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The elementary integral in the axial coordinate. -/
private theorem lintegral_axial_sq {b : ℝ} (hb : 0 < b) :
    (∫⁻ t in Iio (0 : ℝ), if t ^ 2 * b < 1 then ENNReal.ofReal (t ^ 2) else 0) =
      ENNReal.ofReal (1 / (3 * b * Real.sqrt b)) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  let c := 1 / Real.sqrt b
  have hc : 0 < c := by positivity
  have hset : (∫⁻ t in Iio (0 : ℝ), if t ^ 2 * b < 1 then ENNReal.ofReal (t ^ 2) else 0) =
      ∫⁻ t in Ioo (-c) 0, ENNReal.ofReal (t ^ 2) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t < 0
    · have hiff : t ^ 2 * b < 1 ↔ -c < t := by
        have h1 : t ^ 2 * b = (-t * Real.sqrt b) ^ 2 := by rw [mul_pow, hsq]; ring
        rw [h1, sq_lt_one_iff₀ (mul_nonneg (by linarith) hs.le), neg_lt, ← lt_div_iff₀ hs]
      by_cases h : t ^ 2 * b < 1
      · rw [indicator_of_mem (show t ∈ Iio 0 from ht),
          indicator_of_mem (show t ∈ Ioo (-c) 0 from ⟨hiff.mp h, ht⟩), ite_eq_left h]
      · rw [indicator_of_mem (show t ∈ Iio 0 from ht),
          indicator_of_notMem (show t ∉ Ioo (-c) 0 from fun h' => h (hiff.mpr h'.1)), ite_eq_right h]
    · rw [indicator_of_notMem (show t ∉ Iio 0 from ht),
        indicator_of_notMem (show t ∉ Ioo (-c) 0 from fun h' => ht h'.2)]
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun t => sq_nonneg t),
    integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le (by linarith),
    integral_pow]
  congr 1
  unfold c
  have h3 : (-(1 / Real.sqrt b)) ^ (2 + 1) = -(1 / (b * Real.sqrt b)) := by
    rw [neg_pow, div_pow, one_pow, show Real.sqrt b ^ (2 + 1) = b * Real.sqrt b by
      rw [pow_succ, hsq]]
    ring
  rw [h3]
  push_cast
  field_simp
  ring

/-- The gnomonic projection from the ball to the plane `y^⊥`. -/
private theorem lintegral_ball_plane {y : Vel} (hy : y ≠ 0) {G : Vel → ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ x : Vel, if ‖x‖ < 1 then
      (if ⟪x, y⟫ < 0 then ENNReal.ofReal (4 * ‖y‖ ^ 2 * ‖x‖ ^ 2 / ⟪x, y⟫ ^ 2) *
        G (y + (-(‖y‖ ^ 2) / ⟪x, y⟫) • x) else 0) else 0) =
      ENNReal.ofReal (4 / (3 * ‖y‖)) * ∫⁻ u : (Submodule.span ℝ {y})ᗮ,
        G u / ENNReal.ofReal (Real.sqrt (‖y‖ ^ 2 + ‖(u : Vel)‖ ^ 2)) := by
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hey : ⟪‖y‖⁻¹ • y, y⟫ = ‖y‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hpy (p : (Submodule.span ℝ {y})ᗮ) : ⟪(p : Vel), y⟫ = 0 := by
    have h := p.property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h
    rwa [real_inner_comm]
  have hpe (p : (Submodule.span ℝ {y})ᗮ) : ⟪‖y‖⁻¹ • y, (p : Vel)⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hpy, mul_zero]
  have he : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  have hnorm (t : ℝ) (p : (Submodule.span ℝ {y})ᗮ) :
      ‖t • (‖y‖⁻¹ • y) + (p : Vel)‖ ^ 2 = t ^ 2 + ‖(p : Vel)‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hpe, mul_zero, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hinner (t : ℝ) (p : (Submodule.span ℝ {y})ᗮ) :
      ⟪t • (‖y‖⁻¹ • y) + (p : Vel), y⟫ = t * ‖y‖ := by
    rw [inner_add_left, real_inner_smul_left, hey, hpy, add_zero]
  let Φ := fun x : Vel => if ‖x‖ < 1 then
      (if ⟪x, y⟫ < 0 then ENNReal.ofReal (4 * ‖y‖ ^ 2 * ‖x‖ ^ 2 / ⟪x, y⟫ ^ 2) *
        G (y + (-(‖y‖ ^ 2) / ⟪x, y⟫) • x) else 0) else 0
  have hΦ : Measurable Φ := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (Measurable.mul (by fun_prop) (hG.comp (by fun_prop))) measurable_const)
      measurable_const
  let Ψ := fun (t : ℝ) (q : (Submodule.span ℝ {y})ᗮ) =>
    if t ^ 2 * (1 + ‖(q : Vel)‖ ^ 2) < 1 then
      ENNReal.ofReal (4 * (1 + ‖(q : Vel)‖ ^ 2)) * G (‖y‖ • (q : Vel)) else 0
  have hΨ : Measurable (Function.uncurry Ψ) := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (Measurable.mul (by fun_prop) (hG.comp (by fun_prop))) measurable_const
  have hstep (t : ℝ) : (∫⁻ p : (Submodule.span ℝ {y})ᗮ, Φ (t • (‖y‖⁻¹ • y) + (p : Vel))) =
      (Iio 0).indicator (fun t => ∫⁻ q, ENNReal.ofReal (t ^ 2) * Ψ t q) t := by
    by_cases ht : t < 0
    · rw [indicator_of_mem (show t ∈ Iio 0 from ht),
        lintegral_plane_smul hy (f := fun p => Φ (t • (‖y‖⁻¹ • y) + (p : Vel)))
          (hΦ.comp (by fun_prop)) (neg_ne_zero.mpr ht.ne),
        neg_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun q => ?_
      congr 1
      have hq : (((-t) • q : (Submodule.span ℝ {y})ᗮ) : Vel) = (-t) • (q : Vel) := rfl
      have hn2 : ‖t • (‖y‖⁻¹ • y) + (-t) • (q : Vel)‖ ^ 2 = t ^ 2 * (1 + ‖(q : Vel)‖ ^ 2) := by
        have h := hnorm t ((-t) • q)
        rw [hq] at h
        rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
        ring
      have hi : ⟪t • (‖y‖⁻¹ • y) + (-t) • (q : Vel), y⟫ = t * ‖y‖ := by
        have h := hinner t ((-t) • q)
        rwa [hq] at h
      have hlt : t * ‖y‖ < 0 := mul_neg_of_neg_of_pos ht ha
      have hiff : ‖t • (‖y‖⁻¹ • y) + (-t) • (q : Vel)‖ < 1 ↔
          t ^ 2 * (1 + ‖(q : Vel)‖ ^ 2) < 1 := by
        rw [← hn2, sq_lt_one_iff₀ (norm_nonneg _)]
      simp only [Φ, Ψ, hq, hi, hiff, hlt, ite_true]
      have ht0 : t ≠ 0 := ht.ne
      split_ifs
      · congr 1
        · congr 1
          rw [hn2]
          field_simp
        · congr 1
          match_scalars
          · field_simp
            ring
          · field_simp
      · rfl
    · rw [indicator_of_notMem (show t ∉ Iio 0 from ht)]
      refine (lintegral_congr fun p => ?_).trans lintegral_zero
      have hlt : ¬ t * ‖y‖ < 0 := fun h => ht (neg_of_mul_neg_left h ha.le)
      simp only [Φ, hinner, hlt, ite_false, ite_self]
  rw [lintegral_frame hy hΦ]
  simp_rw [hstep]
  have hm : Measurable (fun p : ℝ × (Submodule.span ℝ {y})ᗮ =>
      ENNReal.ofReal (p.1 ^ 2) * Function.uncurry Ψ p) := Measurable.mul (by fun_prop) hΨ
  rw [lintegral_indicator measurableSet_Iio, lintegral_lintegral_swap hm.aemeasurable]
  have hq (q : (Submodule.span ℝ {y})ᗮ) : (∫⁻ t in Iio 0, ENNReal.ofReal (t ^ 2) * Ψ t q) =
      ENNReal.ofReal (4 / (3 * Real.sqrt (1 + ‖(q : Vel)‖ ^ 2))) * G (‖y‖ • (q : Vel)) := by
    have hb : 0 < 1 + ‖(q : Vel)‖ ^ 2 := by positivity
    have hsb : 0 < Real.sqrt (1 + ‖(q : Vel)‖ ^ 2) := Real.sqrt_pos.mpr hb
    have h1 (t : ℝ) : ENNReal.ofReal (t ^ 2) * Ψ t q =
        (if t ^ 2 * (1 + ‖(q : Vel)‖ ^ 2) < 1 then ENNReal.ofReal (t ^ 2) else 0) *
          (ENNReal.ofReal (4 * (1 + ‖(q : Vel)‖ ^ 2)) * G (‖y‖ • (q : Vel))) := by
      simp only [Ψ]
      split_ifs <;> simp
    simp_rw [h1]
    rw [lintegral_mul_const _ (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (by fun_prop) measurable_const), lintegral_axial_sq hb, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  simp_rw [hq]
  have hR := lintegral_plane_smul hy (f := fun u : (Submodule.span ℝ {y})ᗮ =>
    G u / ENNReal.ofReal (Real.sqrt (‖y‖ ^ 2 + ‖(u : Vel)‖ ^ 2))) (by fun_prop) ha.ne'
  rw [hR, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  have hsb : 0 < Real.sqrt (1 + ‖(q : Vel)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sqrt (‖y‖ ^ 2 + ‖((‖y‖ • q : (Submodule.span ℝ {y})ᗮ) : Vel)‖ ^ 2) =
      ‖y‖ * Real.sqrt (1 + ‖(q : Vel)‖ ^ 2) := by
    have hc : ((‖y‖ • q : (Submodule.span ℝ {y})ᗮ) : Vel) = ‖y‖ • (q : Vel) := rfl
    rw [hc, norm_smul, Real.norm_of_nonneg ha.le,
      show ‖y‖ ^ 2 + (‖y‖ * ‖(q : Vel)‖) ^ 2 = ‖y‖ ^ 2 * (1 + ‖(q : Vel)‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  rw [hs, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- The density of the fixed-direction change of variables, as a function of
the scattering direction (not normalised) and the outgoing offset `y`. -/
private def hemi (F : Vel → Vel → ℝ≥0∞) (v σ y : Vel) : ℝ≥0∞ :=
  if ⟪σ, y⟫ < 0 then
    ENNReal.ofReal (4 * ‖y‖ ^ 2 / ⟪σ, y⟫ ^ 2) * F (v + y) (v + (y + (-(‖y‖ ^ 2) / ⟪σ, y⟫) • σ))
  else 0

private theorem hemi_measurable {F : Vel → Vel → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (v : Vel) : Measurable (fun p : Vel × Vel => hemi F v p.1 p.2) := by
  unfold hemi
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (Measurable.mul (by fun_prop) ?_) measurable_const
  exact hF.comp (show Measurable (fun p : Vel × Vel =>
    (v + p.2, v + (p.2 + (-(‖p.2‖ ^ 2) / ⟪p.1, p.2⟫) • p.1))) by fun_prop)

/-- The hemisphere integral for a fixed outgoing offset `y ≠ 0`. -/
private theorem hemi_sphere {F : Vel → Vel → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (v : Vel) {y : Vel} (hy : y ≠ 0) :
    (∫⁻ σ, hemi F v σ.val y ∂scattering) =
      ENNReal.ofReal (1 / (Real.pi * ‖y‖)) * ∫⁻ u : (Submodule.span ℝ {y})ᗮ,
        F (v + y) (v + u) / ENNReal.ofReal (Real.sqrt (‖y‖ ^ 2 + ‖(u : Vel)‖ ^ 2)) := by
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hg : Measurable (fun x => hemi F v x y) :=
    (hemi_measurable hF v).comp (measurable_id.prodMk measurable_const)
  have hG : Measurable (fun u => F (v + y) (v + u)) :=
    hF.comp (show Measurable (fun u : Vel => (v + y, v + u)) by fun_prop)
  have h₁ := lintegral_ball_sphere hg
  have h₂ := lintegral_ball_plane hy hG
  have hx (x : Vel) : (if ‖x‖ < 1 then hemi F v (‖x‖⁻¹ • x) y else 0) =
      if ‖x‖ < 1 then
        (if ⟪x, y⟫ < 0 then ENNReal.ofReal (4 * ‖y‖ ^ 2 * ‖x‖ ^ 2 / ⟪x, y⟫ ^ 2) *
          F (v + y) (v + (y + (-(‖y‖ ^ 2) / ⟪x, y⟫) • x)) else 0) else 0 := by
    by_cases h0 : x = 0
    · simp [h0, hemi]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have hi : ⟪‖x‖⁻¹ • x, y⟫ = ‖x‖⁻¹ * ⟪x, y⟫ := real_inner_smul_left _ _ _
    have hneg : ‖x‖⁻¹ * ⟪x, y⟫ < 0 ↔ ⟪x, y⟫ < 0 := by
      constructor
      · intro h; by_contra! h'; exact h.not_ge (mul_nonneg (by positivity) h')
      · intro h; exact mul_neg_of_pos_of_neg (by positivity) h
    by_cases hs : ⟪x, y⟫ < 0
    · have hs' := hs.ne
      have e₁ : 4 * ‖y‖ ^ 2 / (‖x‖⁻¹ * ⟪x, y⟫) ^ 2 = 4 * ‖y‖ ^ 2 * ‖x‖ ^ 2 / ⟪x, y⟫ ^ 2 := by
        field_simp
      have e₂ : (-(‖y‖ ^ 2) / (‖x‖⁻¹ * ⟪x, y⟫)) • (‖x‖⁻¹ • x) =
          (-(‖y‖ ^ 2) / ⟪x, y⟫) • x := by
        rw [smul_smul]
        congr 1
        field_simp
      simp only [hemi, hi, hneg, hs, ite_true, e₁, e₂]
    · simp only [hemi, hi, hneg, hs, ite_false]
  simp_rw [hx] at h₁
  rw [h₁] at h₂
  have hc : ENNReal.ofReal (4 / (3 * ‖y‖)) =
      ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (1 / (Real.pi * ‖y‖)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hc, mul_assoc] at h₂
  exact (ENNReal.mul_right_inj (by positivity) ENNReal.ofReal_ne_top).mp h₂

/-- At a fixed scattering direction, the outgoing offset of the second
particle determines the incoming partner. -/
private theorem hemi_fixed {F : Vel → Vel → ℝ≥0∞} (v : Vel) (σ : sphere (0 : Vel) 1) :
    (∫⁻ w, F (postW v w σ.val) (postV v w σ.val)) = ∫⁻ y, hemi F v σ.val y := by
  have hs : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  have hW (w : Vel) : postW v (v + w) σ.val = v + (1 / 2 : ℝ) • (w - ‖w‖ • σ.val) := by
    rw [postW, norm_sub_rev, add_sub_cancel_left]
    module
  have hV (w : Vel) : postV v (v + w) σ.val =
      v + ((1 / 2 : ℝ) • (w - ‖w‖ • σ.val) + ‖w‖ • σ.val) := by
    rw [postV, norm_sub_rev, add_sub_cancel_left]
    module
  rw [← lintegral_add_left_eq_self (fun w => F (postW v w σ.val) (postV v w σ.val)) v]
  simp_rw [hW, hV]
  refine (lintegral_postW_fixed σ.val hs (fun y r => F (v + y) (v + (y + r • σ.val)))).trans ?_
  rw [← lintegral_indicator (measurableSet_lt (by fun_prop) measurable_const)]
  exact lintegral_congr fun y => by simp only [Set.indicator, mem_ofPred_eq, hemi]

/-- Carleman's representation `eq:carl` (2.5) for a general non-negative integrand
of the two outgoing velocities. -/
theorem carleman (v : Vel) {F : Vel → Vel → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        ∫⁻ y : (Submodule.span ℝ {z})ᗮ,
          F (v + z) (v + y) / ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := by
  have hm : Measurable (fun p : CollisionSpace =>
      F (postW v p.1 p.2.val) (postV v p.1 p.2.val)) := by
    refine hF.comp (show Measurable (fun p : CollisionSpace =>
      (postW v p.1 p.2.val, postV v p.1 p.2.val)) from ?_)
    unfold postW postV
    fun_prop
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  have hneg : (∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫⁻ p, F (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure := by
    rw [← hp.lintegral_comp hm]
    refine lintegral_congr fun p => ?_
    simp only [Prod.map, id, coe_neg_sphere, postV, postW, smul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg]
  rw [hneg]
  change (∫⁻ p, F (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂volume.prod scattering) = _
  rw [lintegral_prod_symm' _ hm]
  simp_rw [hemi_fixed]
  have hm' : Measurable (fun p : sphere (0 : Vel) 1 × Vel => hemi F v p.1.val p.2) :=
    (hemi_measurable hF v).comp (measurable_subtype_coe.prodMap measurable_id)
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  refine lintegral_congr fun y => ?_
  by_cases hy : y = 0
  · subst hy
    simp [hemi]
  · exact hemi_sphere hF v hy

end BoltzmannBlowup.Torus
