module

public import BoltzmannSoft.Characteristics.BoundedAngle
public import BoltzmannSoft.Characteristics.Radial
public import BoltzmannSoft.Angular.Majorant
public import BoltzmannSoft.Angular.LogRadial
public import BoltzmannSoft.Mild.Map

/-!
# Uniform quadratic gain for a bounded angular density

For the remark after `eq:gain` (2.9) in §2.5, `GasBall.gain_bounded`
integrates the angular power estimate against the radial profile.
Dropping the Gaussians yields `gain_bounded_uniform` for all times and
positions when |v| ≤ 1. In particular, the gain integral converges
absolutely even at the focusing point.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannSoft

namespace AngularGain

/-- Constant in the uniform gain bound when the angular density is
bounded by B. The exponent η can be any positive number below 2 and
at most the degree of the velocity profile. -/
def boundedCost (k : Kernel) (B η : ℝ) : ℝ :=
  factor k * (max 1 (B / (1 - η / 2)) * radialCost (degree k) η)

/-- Positivity follows from the two strictly positive radial exponents. -/
theorem boundedCost_pos (k : Kernel) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < boundedCost k B η :=
  mul_pos (factor_pos k) (mul_pos (lt_max_of_lt_left zero_lt_one)
    (radialCost_pos (degree_pos k) hη))

private theorem radial_outer (k : Kernel) (η : ℝ) {r : ℝ} (h : 1 ≤ r) :
    LineEstimate.radial (degree k) η 1 r = 1 / r ^ 3 * r ^ (-η) := by
  have hr := zero_lt_one.trans_le h
  rw [LineEstimate.radial, max_eq_right h, Real.div_rpow zero_le_one hr.le,
    Real.one_rpow, Real.rpow_neg hr.le, Real.rpow_sub hr, Real.rpow_add hr,
    Real.rpow_ofNat]
  have hp := Real.rpow_pos_of_pos hr (degree k)
  field_simp

private theorem radial_bound {k : Kernel} {B η : ℝ}
    (hb : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), k.b μ ≤ B)
    (hη : 0 < η) (hp : η ≤ degree k) (hu : η < 2) (u : Vel) :
    radial k 0 u * mean k ‖u‖ ≤ max 1 (B / (1 - η / 2)) *
      LineEstimate.radial (degree k) η 1 ‖u‖ := by
  rcases le_total ‖u‖ 1 with h | h
  · rw [LineEstimate.radial_inner _ _ zero_lt_one h, degree, add_sub_cancel_left]
    exact (mul_le_of_le_one_right (radial_nonneg k 0 u) (mean_le_one k _)).trans
      ((radial_le_speed k 0 u).trans
        (le_mul_of_one_le_left (speed_nonneg k u) (le_max_left _ _)))
  · have hr := zero_lt_one.trans_le h
    have hm := mean_le_power hb hη hp hu hr
    have hm' := hm.trans (mul_le_mul_of_nonneg_right
      (le_max_right 1 (B / (1 - η / 2))) (Real.rpow_nonneg hr.le _))
    have he : radial k 0 u ≤ 1 / ‖u‖ ^ 3 := by
      simpa [radial] using AngularLog.profile_exterior k hr
    refine (mul_le_mul he hm' (mean_nonneg k _) (by positivity)).trans_eq ?_
    rw [radial_outer k η h, mul_left_comm]

private theorem gain_pointwise_all {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f)
    (t : ℝ) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1) (u : Vel) (σ : Dir) :
    ‖gainTerm k (f t x) (f t x) v (v-u, σ)‖ ≤
      D ^ 2 * factor k * (radial k 0 u * weightedCap k u σ) := by
  let y := postV v (v-u) σ.val
  let z := postW v (v-u) σ.val
  have hle (w : Vel) : f t x w ≤ D * profile k w := (hf.le t x w).trans
    (mul_le_mul_of_nonneg_left (envelope_le_profile k t x w) hf.radius_nonneg)
  have h := mul_le_mul (hle y) (hle z) (hf.nonneg t x z) ((hf.nonneg t x y).trans (hle y))
  rw [mul_mul_mul_comm D _ D, ← sq] at h
  have hp := profile_product k hv (v-u) σ
  rw [sub_sub_cancel] at hp
  change ‖collisionWeight k (v - (v-u)) σ * (f t x y * f t x z)‖ ≤ _
  rw [sub_sub_cancel, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (collisionWeight_nonneg _ _ _)
    (mul_nonneg (hf.nonneg _ _ _) (hf.nonneg _ _ _)))]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg D)))
    (collisionWeight_nonneg k u σ)).trans_eq ?_
  simp only [collisionWeight, radial, weightedCap, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, Real.exp_zero, mul_one]
  ring

private theorem relative_majorant (v : Vel) {G H : CollisionSpace → ℝ}
    (hm : Measurable G) (hi : Integrable H collisionMeasure)
    (hd : ∀ z : CollisionSpace, ‖G (v - z.1, z.2)‖ ≤ H z) :
    Integrable G collisionMeasure ∧ |∫ z, G z ∂collisionMeasure| ≤
      ∫ z, H z ∂collisionMeasure := by
  let e := (MeasurableEquiv.subLeft v).prodCongr (MeasurableEquiv.refl Dir)
  have hee : MeasurePreserving e collisionMeasure collisionMeasure :=
    (Measure.measurePreserving_sub_left (volume : Measure Vel) v).prod
      (MeasurePreserving.id scattering)
  have hdom : ∀ᵐ z ∂collisionMeasure, ‖(G ∘ e) z‖ ≤ H z := ae_of_all _ hd
  have hiG : Integrable (G ∘ e) collisionMeasure :=
    hi.mono' (hm.comp e.measurable).aestronglyMeasurable hdom
  have hG := (hee.integrable_comp_emb e.measurableEmbedding (g := G)).mp hiG
  refine ⟨hG, ?_⟩
  rw [← hee.integral_comp', ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi hdom

end AngularGain

open AngularGain

/-- Quantitative uniform gain bound and absolute convergence, including
at the focus, under an essential bound on the symmetrised kernel. -/
theorem GasBall.gain_bounded {k : Kernel} {f : Gas} {D B η : ℝ} (hf : GasBall k D f)
    (hb : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), k.b μ ≤ B)
    (hη : 0 < η) (hp : η ≤ degree k) (hu : η < 2)
    (t : ℝ) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1) :
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
      |gain k f f t x v| ≤ D ^ 2 * boundedCost k B η := by
  let C := max 1 (B / (1 - η / 2))
  obtain ⟨hi, he⟩ := LineEstimate.radial_integral (degree_pos k) hη zero_lt_one
  obtain ⟨hi', he'⟩ := radial_cap_integral k 0 (hi.const_mul C) (radial_bound hb hη hp hu)
  have hmap : Measurable (fun z : CollisionSpace => ((t,x,v),z)) := by fun_prop
  have hm := (gainTerm_measurable k hf.1 hf.1).comp hmap
  simp only [Function.comp_def] at hm
  have hd (z : CollisionSpace) := gain_pointwise_all hf t x hv z.1 z.2
  have hfinal := relative_majorant v hm (hi'.const_mul (D ^ 2 * factor k)) hd
  have hI := hfinal.1
  have hbound := hfinal.2
  refine ⟨hI, hbound.trans ?_⟩
  rw [integral_const_mul]
  rw [integral_const_mul, he, Real.one_rpow, mul_one] at he'
  refine (mul_le_mul_of_nonneg_left he'
    (mul_nonneg (sq_nonneg D) (factor_pos k).le)).trans_eq ?_
  rw [boundedCost, mul_assoc]

/-- The bounded-density observation following (2.9). The same constant
works for every amplitude, every mild fixed point and every time. -/
theorem gain_bounded_uniform {k : Kernel} {B : ℝ}
    (hb : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), k.angular.density μ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ} {f : Gas}, IsMildFixedPoint k d f →
      ∀ (t : ℝ) (x v : Vel), ‖v‖ ≤ 1 →
        Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
        |gain k f f t x v| ≤ C * d ^ 2 := by
  have hh := lt_min_iff.mp (kappa_lt k)
  refine ⟨4 * boundedCost k B (kappa k), mul_pos (by norm_num)
    (boundedCost_pos k B (kappa_pos k)), ?_⟩
  intro d f hf t x v hv
  obtain ⟨hi, hg⟩ := hf.1.gain_bounded (Kernel.b_ae_le hb) (kappa_pos k) hh.2.le
    (hh.1.trans (by norm_num)) t x hv
  exact ⟨hi, hg.trans_eq (by ring)⟩

end BoltzmannSoft
