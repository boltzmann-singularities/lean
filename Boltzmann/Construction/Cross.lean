module

public import Boltzmann.Construction.Rescaling
public import Boltzmann.Construction.Glaeser
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absorption of the cross term

Section 4, (4.8) `eq:cross`. Young's inequality with the weight √a implements the
Cauchy–Schwarz and absorption steps in one estimate. The parameter `a` runs along
the jump segment. All interchanges of integrals use absolute integrability
obtained from the two squared factors.

Main declarations
* `cross_product`
* `cross_taylor_absorption`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {η K D a : ℝ}

/-- Integral of the singular weight arising from angular rescaling. -/
theorem cross_segment_weight :
    IntegrableOn (fun a : ℝ => (Real.sqrt a)⁻¹) (Ioc 0 1) ∧
      (∫ a in Ioc (0 : ℝ) 1, (Real.sqrt a)⁻¹) = 2 := by
  have he : (fun a : ℝ => (Real.sqrt a)⁻¹) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun a => a ^ (-(1 / 2) : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ha.1.le]
  constructor
  · exact (integrable_congr he).mpr
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1
  rw [integral_congr_ae he, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

/-- A weighted Young bound allowing a zero first factor. -/
theorem cross_young {t u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b)
    (ht : t ^ 2 ≤ u * v) :
    |t| ≤ (b / 2) * v + (1 / (2 * b)) * u := by
  have h : (2 * b * |t|) ^ 2 ≤ (b ^ 2 * v + u) ^ 2 := by
    rw [mul_pow, sq_abs]
    linarith [sq_nonneg (b ^ 2 * v - u), mul_le_mul_of_nonneg_left ht (sq_nonneg b)]
  have h' := le_of_sq_le_sq h (by positivity)
  field_simp
  linarith

private theorem cross_slice {t u v : X → ℝ} (hη : 0 < η) (ha : 0 < a)
    (hm : AEStronglyMeasurable t μ) (hiu : Integrable u μ) (hiv : Integrable v μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ u x ∧ 0 ≤ v x ∧ t x ^ 2 ≤ u x * v x)
    (hV : (∫ x, v x ∂μ) ≤ K / a * D) :
    Integrable t μ ∧
      (∫ x, ‖t x‖ ∂μ) ≤ (Real.sqrt a)⁻¹ *
        ((η * K * D + (∫ x, u x ∂μ) / η) / 2) := by
  let b := η * Real.sqrt a
  have hpos : 0 < b := by unfold b; positivity
  have h : ∀ᵐ x ∂μ, ‖t x‖ ≤ (b / 2) * v x + (1 / (2 * b)) * u x := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    exact cross_young hx.1 hx.2.1 hpos hx.2.2
  have h₁ := hiv.const_mul (b / 2)
  have h₂ := hiu.const_mul (1 / (2 * b))
  have hi := (h₁.add h₂).mono' hm h
  refine ⟨hi, (integral_mono_ae hi.norm (h₁.add h₂) h).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hV
    (by positivity : 0 ≤ b / 2)) _)
  have ha' := Real.sqrt_pos.mpr ha
  unfold b
  apply le_of_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt ha.le]
  ring

/-- Absorb a product into an arbitrarily small fraction of the dissipative
integral `D`. The estimate also proves absolute integrability before
interchanging the segment and collision integrations. -/
theorem cross_product [SFinite μ] {ζ : ℝ} (hK : 0 < K) (hζ : 0 < ζ)
    {u : X → ℝ} {v t : ℝ → X → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry t) ((volume.restrict (Ioc 0 1)).prod μ))
    (hiu : Integrable u μ)
    (hiv : ∀ a ∈ Ioc (0 : ℝ) 1, Integrable (v a) μ)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ᵐ x ∂μ, 0 ≤ u x ∧ 0 ≤ v a x ∧ t a x ^ 2 ≤ u x * v a x)
    (hV : ∀ a ∈ Ioc (0 : ℝ) 1, (∫ x, v a x ∂μ) ≤ K / a * D) :
    Integrable (Function.uncurry t) ((volume.restrict (Ioc 0 1)).prod μ) ∧
      (∫ x, ∫ a in Ioc (0 : ℝ) 1, ‖t a x‖ ∂volume ∂μ) ≤
        ζ * D + K / ζ * ∫ x, u x ∂μ := by
  let η := ζ / K
  have hη : 0 < η := div_pos hζ hK
  let C := (η * K * D + (∫ x, u x ∂μ) / η) / 2
  have hs : ∀ᵐ a ∂volume.restrict (Ioc (0 : ℝ) 1), Integrable (t a) μ ∧
      (∫ x, ‖t a x‖ ∂μ) ≤ (Real.sqrt a)⁻¹ * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hm.prodMk_left] with a ha hma
    exact cross_slice hη ha.1 hma hiu (hiv a ha) (hb a ha) (hV a ha)
  have hi := cross_segment_weight.1.mul_const C
  have hmain : Integrable (fun a => ∫ x, ‖t a x‖ ∂μ) (volume.restrict (Ioc 0 1)) := by
    apply hi.mono' hm.norm.integral_prod_right'
    filter_upwards [hs] with a ha
    change ‖∫ x, ‖t a x‖ ∂μ‖ ≤ _
    have hz : 0 ≤ ∫ x, ‖t a x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    exact ha.2
  have hint := (integrable_prod_iff hm).mpr ⟨hs.mono fun _ ha => ha.1, hmain⟩
  refine ⟨hint, ?_⟩
  rw [← integral_integral_swap (f := fun a x => ‖t a x‖) hint.norm]
  refine (integral_mono_ae hmain hi (hs.mono fun _ ha => ha.2)).trans ?_
  rw [integral_mul_const, cross_segment_weight.2]
  apply le_of_eq
  unfold C η
  field_simp

/-- The two Taylor errors after pairing with a component bounded by `B`.
Here `g` is the first factor in the collision integral, `q` is the jump
divided by the local length scale, `w` is the partner envelope, `M` is the
constant from the low derivatives, and `d` measures the change in the
highest words. The bound is independent of their number. -/
theorem cross_taylor_absorption [SFinite μ] {ζ M B J : ℝ}
    (hK : 0 < K) (hζ : 0 < ζ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {f w g q R : X → ℝ} {d : ℝ → X → ℝ}
    (hcomp : ∀ᵐ x ∂μ, 0 ≤ f x ∧ 0 ≤ w x ∧ |g x| ≤ M * w x ∧ g x ^ 2 ≤ M * w x * f x)
    (hg : Measurable g) (hq : Measurable q) (hd : Measurable (Function.uncurry d))
    (hR : AEStronglyMeasurable R μ)
    (hr : ∀ᵐ x ∂μ, |R x| ≤ B * q x ^ 2 + |q x| * ∫ a in Ioc (0 : ℝ) 1, |d a x|)
    (hi : Integrable (fun x => w x * q x ^ 2) μ)
    (hj : (∫ x, w x * q x ^ 2 ∂μ) ≤ J)
    (hid : ∀ a ∈ Ioc (0 : ℝ) 1, Integrable (fun x => f x * d a x ^ 2) μ)
    (hD : ∀ a ∈ Ioc (0 : ℝ) 1, (∫ x, f x * d a x ^ 2 ∂μ) ≤ K / a * D) :
    Integrable (fun x => B * |g x| * |R x|) μ ∧
      (∫ x, B * |g x| * |R x| ∂μ) ≤ ζ * D + (1 + K / ζ) * M * J * B ^ 2 := by
  let u := fun x => (B ^ 2 * M) * (w x * q x ^ 2)
  let v := fun (a : ℝ) x => f x * d a x ^ 2
  let t := fun (a : ℝ) x => B * g x * q x * d a x
  have hm : Measurable (Function.uncurry t) :=
    (((measurable_const.mul (hg.comp measurable_snd)).mul (hq.comp measurable_snd)).mul hd)
  have hub := hi.const_mul (B ^ 2 * M)
  have hb : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ᵐ x ∂μ,
      0 ≤ u x ∧ 0 ≤ v a x ∧ t a x ^ 2 ≤ u x * v a x := by
    intro a _
    filter_upwards [hcomp] with x hx
    obtain ⟨hf, hw, _, h⟩ := hx
    unfold u v t
    refine ⟨by positivity, by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ B ^ 2 * q x ^ 2 * d a x ^ 2)]
  obtain ⟨hint, hbound⟩ := cross_product hK hζ hm.aestronglyMeasurable hub hid hb hD
  let b := fun x => ∫ a in Ioc (0 : ℝ) 1, ‖t a x‖
  have hib : Integrable b μ := hint.norm.integral_prod_right
  have hle : ∀ᵐ x ∂μ, B * |g x| * |R x| ≤ u x + b x := by
    filter_upwards [hcomp, hr] with x hx hr'
    dsimp only [b, t]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ B * |g x|)).trans
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hx.2.2.1
      (by positivity : 0 ≤ B ^ 2 * q x ^ 2)]
  have hir : Integrable (fun x => B * |g x| * |R x|) μ := by
    refine (hub.add hib).mono'
      (by simpa only [Real.norm_eq_abs] using!
        ((measurable_const (a := B)).mul hg.norm).aestronglyMeasurable.mul hR.norm) ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ B * |g x| * |R x|)]
    exact hx
  refine ⟨hir, (integral_mono_ae hir (hub.add hib) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hub hib]
  change (∫ x, u x ∂μ) + (∫ x, b x ∂μ) ≤ _
  have hu : (∫ x, u x ∂μ) ≤ B ^ 2 * M * J := by
    unfold u
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hj (by positivity)
  change (∫ x, b x ∂μ) ≤ ζ * D + K / ζ * ∫ x, u x ∂μ at hbound
  linarith only [hbound, hu, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K / ζ)]

end Boltzmann
