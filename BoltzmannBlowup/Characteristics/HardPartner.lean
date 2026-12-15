module

public import BoltzmannBlowup.Collision.Product
public import BoltzmannBlowup.Characteristics.Cylinder
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp

/-!
# Partner velocity integration for hard spheres

In (2.4), write w = x e + y in a frame with first axis along v.
Then Δ = V²(1 + x²) + ‖y‖². Keeping the x dependence in Δ and
the y dependence in S reduces the integral to a product. This also
handles v = 0 and the restricted region needed for (2.8).

§2.2, `eq:angular` (2.4). Main declarations `hard_partner_integral` and `hard_partner_small`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup

/-- The velocity-dependent part of the angular majorant at γ = 1. -/
def hardPartner (v w : Vel) : ℝ :=
  bracket v ^ 4 / (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 *
    (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2))

/-- The plane transverse to the axis used to integrate the hard-sphere bound. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Radial decay of the majorant on the transverse plane. -/
private def planeDecay (r : ℝ) : ℝ := ((1 + r ^ 2) ^ 2)⁻¹

private theorem plane_radial :
    (∫ r in Ioi (0 : ℝ), r * planeDecay r) = 1 / 2 := by
  let F := fun r : ℝ => (-1 / 2 : ℝ) * (1 + r ^ 2)⁻¹
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * planeDecay r) r := by
    intro r _
    have h := (((hasDerivAt_pow 2 r).const_add 1).inv
      (show 1 + r ^ 2 ≠ 0 by positivity)).const_mul (-1 / 2 : ℝ)
    convert! h using 1
    unfold planeDecay
    norm_num
    ring
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * planeDecay r := by
    intro r hr
    have : 0 < r := hr
    unfold planeDecay
    positivity
  have ht : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun r => ?_) tendsto_id
    change r ≤ 1 + r ^ 2
    nlinarith [sq_nonneg (r - 1)]
  have hl : Tendsto F atTop (𝓝 0) := by
    have ht' := ht.inv_tendsto_atTop.const_mul (-1 / 2 : ℝ)
    rw [mul_zero] at ht'
    exact ht'
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hl
  norm_num [F] at h
  exact h

private theorem plane_integral :
    (∫ y : Plane, planeDecay ‖y‖) = Real.pi := by
  have hv : volume.real (ball (0 : Plane) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [integral_fun_norm_addHaar (volume : Measure Plane) planeDecay,
    show Module.finrank ℝ Plane = 2 by simp [Plane], hv]
  simp only [show 2 - 1 = (1 : ℕ) by rfl, pow_one, smul_eq_mul, nsmul_eq_mul, plane_radial]
  push_cast
  ring

private theorem aligned_axis (v : Vel) :
    ∃ e : sphere (0 : Vel) 1, v = ‖v‖ • e.val := by
  by_cases hv : v = 0
  · refine ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ?_⟩, by simp [hv]⟩
    rw [mem_sphere, dist_zero_right]
    simp
  have h := norm_ne_zero_iff.mpr hv
  refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_⟩
  · rw [mem_sphere, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ h]
  · exact (smul_inv_smul₀ h v).symm

private theorem scaled_ratio {V S D x y : ℝ} (hv : 0 < V)
    (hs : V ^ 2 + y ^ 2 ≤ 2 * S) (hd : V ^ 2 * (1 + x ^ 2) ≤ D) :
    V ^ 4 / (S ^ 2 * D) ≤
      4 / V ^ 2 * ((1 + x ^ 2)⁻¹ * planeDecay (V⁻¹ * y)) := by
  let p := 1 + (V⁻¹ * y) ^ 2
  have hp : 0 < p := by unfold p; positivity
  have h : V ^ 2 * p / 2 ≤ S := by
    have he : V ^ 2 * p = V ^ 2 + y ^ 2 := by
      unfold p
      field_simp
    rw [he]
    linarith
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (V ^ 2 * p / 2) ^ 2 * (V ^ 2 * (1 + x ^ 2)))
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2) hd (by positivity) (sq_nonneg S))).trans ?_
  change _ ≤ 4 / V ^ 2 * ((1 + x ^ 2)⁻¹ * (p ^ 2)⁻¹)
  exact le_of_eq (by field_simp; ring)

private theorem hardPartner_le (v w : Vel) (e : sphere (0 : Vel) 1)
    (he : v = ‖v‖ • e.val) :
    hardPartner v w ≤ 4 / bracket v ^ 2 * ((1 + (inner ℝ e.val w) ^ 2)⁻¹ *
      planeDecay ((bracket v)⁻¹ * ‖w - (inner ℝ e.val w) • e.val‖)) := by
  have hu : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
  have hi : inner ℝ v w = ‖v‖ * inner ℝ e.val w :=
    (congrArg (fun z => inner ℝ z w) he).trans (real_inner_smul_left _ _ _)
  have hx := transverse_sq w e.val hu
  unfold hardPartner
  apply scaled_ratio (by unfold bracket; positivity)
  · rw [bracket_sq w]
    linarith only [hx, sq_nonneg (inner ℝ e.val w)]
  · rw [hi, bracket_sq v]
    nlinarith only [hx, sq_nonneg ‖w - (inner ℝ e.val w) • e.val‖]

private theorem frame_comparison (e : sphere (0 : Vel) 1)
    (V : ℝ) (g : Vel → ℝ) (b : ℝ → ℝ) (hm : Measurable g)
    (hb : Integrable fun y : Plane => b ‖y‖)
    (h : ∀ w, ‖g w‖ ≤ 4 / V ^ 2 * ((1 + (inner ℝ e.val w) ^ 2)⁻¹ *
      b ‖w - (inner ℝ e.val w) • e.val‖)) :
    Integrable g ∧ (∫ w, g w) ≤ 4 / V ^ 2 * (Real.pi * ∫ y : Plane, b ‖y‖) := by
  obtain ⟨f, hf, hcoord⟩ := exists_frame e
  let P (z : ℝ × Plane) := (1 + z.1 ^ 2)⁻¹ * b ‖z.2‖
  have hP : Integrable P := integrable_inv_one_add_sq.mul_prod hb
  have hF := (hf.integrable_comp_of_integrable hP).const_mul (4 / V ^ 2)
  have hbound (w : Vel) : ‖g w‖ ≤ 4 / V ^ 2 * (P ∘ f) w := by
    obtain ⟨h₁, h₂⟩ := hcoord w
    have hs : (f w).1 ^ 2 = (inner ℝ e.val w) ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h₁
      rw [← sq_abs (f w).1, h₁, sq_abs]
    simp only [Function.comp_apply, P, hs, h₂]
    exact h w
  have hi := hF.mono' hm.aestronglyMeasurable (ae_of_all _ hbound)
  have hle (w : Vel) : g w ≤ 4 / V ^ 2 * (P ∘ f) w := by
    have h := hbound w
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine ⟨hi, (integral_mono hi hF hle).trans ?_⟩
  rw [integral_const_mul, show (∫ w, (P ∘ f) w) = ∫ z, P z from hf.integral_comp' P]
  have hprod : (∫ z, P z) = Real.pi * ∫ y : Plane, b ‖y‖ := by
    change (∫ z : ℝ × Plane, (1 + z.1 ^ 2)⁻¹ * b ‖z.2‖ ∂(volume.prod volume)) = _
    rw [integral_prod_mul (fun x : ℝ => (1 + x ^ 2)⁻¹) (fun y : Plane => b ‖y‖),
      integral_univ_inv_one_add_sq]
  exact le_of_eq (congrArg (fun x => 4 / V ^ 2 * x) hprod)

private theorem hardPartner_measurable (v : Vel) : Measurable (hardPartner v) := by
  unfold hardPartner bracket
  fun_prop

private theorem hardPartner_nonneg (v w : Vel) : 0 ≤ hardPartner v w := by
  unfold hardPartner
  positivity

/-- Uniform estimate in the partner variable in (2.4) at γ = 1. -/
theorem hard_partner_integral (v : Vel) :
    Integrable (hardPartner v) ∧ (∫ w, hardPartner v w) ≤ 4 * Real.pi ^ 2 := by
  let V := bracket v
  have hv : 0 < V := by unfold V bracket; positivity
  obtain ⟨e, he⟩ := aligned_axis v
  let b := fun r : ℝ => planeDecay (V⁻¹ * r)
  have hb : (∫ y : Plane, b ‖y‖) = V ^ 2 * Real.pi := by
    have hh (y : Plane) : b ‖y‖ = planeDecay ‖V⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
      (fun y : Plane => planeDecay ‖y‖) hv.le
    simp only [show Module.finrank ℝ Plane = 2 by simp [Plane], smul_eq_mul, plane_integral] at h
    simp_rw [hh]
    exact h
  have hi : Integrable (fun y : Plane => b ‖y‖) := by
    by_contra hn
    rw [integral_undef hn] at hb
    exact (by positivity : 0 < V ^ 2 * Real.pi).ne hb
  obtain ⟨h, hbound⟩ := frame_comparison e V (hardPartner v) b
    (hardPartner_measurable v) hi (fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hardPartner_nonneg v w)]
      exact hardPartner_le v w e he)
  rw [hb] at hbound
  exact ⟨h, hbound.trans_eq (by field_simp)⟩

/-- Restricted form of the partner estimate. The projection of this
velocity ball lies in a disk of radius δ V. -/
theorem hard_partner_small (v : Vel) {δ : ℝ} (hδ : 0 < δ) :
    (∫ w in ball (0 : Vel) (δ * bracket v), hardPartner v w) ≤
      4 * Real.pi ^ 2 * δ ^ 2 := by
  let V := bracket v
  have hv : 0 < V := by unfold V bracket; positivity
  let R := δ * V
  have hR : 0 < R := mul_pos hδ hv
  obtain ⟨e, he⟩ := aligned_axis v
  have hu : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
  let b := fun r : ℝ => if r < R then (1 : ℝ) else 0
  have hb : (∫ y : Plane, b ‖y‖) = R ^ 2 * Real.pi := by
    have hfun : (fun y : Plane => b ‖y‖) =
        (ball (0 : Plane) R).indicator (fun _ => (1 : ℝ)) := by
      funext y
      simp only [b, indicator, mem_ball, dist_zero_right]
    rw [hfun, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have hi : Integrable (fun y : Plane => b ‖y‖) := by
    by_contra hn
    rw [integral_undef hn] at hb
    exact (by positivity : 0 < R ^ 2 * Real.pi).ne hb
  let g := (ball (0 : Vel) R).indicator (hardPartner v)
  have hcmp (w : Vel) : ‖g w‖ ≤ 4 / V ^ 2 * ((1 + (inner ℝ e.val w) ^ 2)⁻¹ *
      b ‖w - (inner ℝ e.val w) • e.val‖) := by
    by_cases hw : w ∈ ball (0 : Vel) R
    · have hr : ‖w‖ < R := by simpa only [mem_ball, dist_zero_right] using hw
      have hy : ‖w - (inner ℝ e.val w) • e.val‖ < R := by
        refine lt_of_le_of_lt (le_of_sq_le_sq ?_ (norm_nonneg w)) hr
        rw [transverse_sq w e.val hu]
        exact sub_le_self _ (sq_nonneg _)
      unfold g b
      rw [indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (hardPartner_nonneg v w), ite_eq_left hy]
      refine (hardPartner_le v w e he).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      unfold planeDecay
      rw [← one_div]
      exact (one_div_le_one_div_of_le zero_lt_one
        (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))).trans (by norm_num)
    · unfold g b
      rw [indicator_of_notMem hw, norm_zero]
      split <;> positivity
  have hbound := (frame_comparison e V g b
    ((hardPartner_measurable v).indicator measurableSet_ball) hi hcmp).2
  unfold g at hbound
  rw [integral_indicator measurableSet_ball, hb] at hbound
  refine hbound.trans_eq ?_
  unfold R
  field_simp

end BoltzmannBlowup
