module

public import BoltzmannBlowup.Collision.Radial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.GCongr

/-!
# Absorption of the gain with a slow outgoing partner

The last paragraph of Remark 3 (`rem:schwartz`) discusses propagation of
high velocity weights for (1.1), `eq:boltzmann`. In the contribution to
the gain with one slow outgoing partner, the remaining weight depends
on the ratio of the incoming relative speed r to the distance a between
that partner and v. With the angular normalisation of (1.1), the radial
integration has density 2/a on r ≥ a. For a > 0 the affine substitution
x = 1 + (r/a − 1)/4 gives total mass 64/254 for the majorant. This lets
the loss absorb the contribution.

Main declarations `near_partner_radial` and `lintegral_near_partner`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

private theorem near_decay_integral :
    (∫⁻ x : ℝ in Ici 1, ENNReal.ofReal ((x ^ 255)⁻¹)) = ENNReal.ofReal (1 / 254) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ (-255 : ℝ)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hn : 0 ≤ᵐ[volume.restrict (Ici (1 : ℝ))] fun x => x ^ (-255 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact Real.rpow_nonneg (zero_le_one.trans hx) _
  calc
    _ = ∫⁻ x : ℝ in Ici 1, ENNReal.ofReal (x ^ (-255 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
      rw [Real.rpow_neg (zero_le_one.trans hx), Real.rpow_ofNat]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ici_eq_integral_Ioi,
        integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
      norm_num

/-- The radial factor of the near-partner gain has mass at most one half.
The endpoint at zero contributes zero with the quotient convention in Lean. -/
theorem near_partner_radial {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (2 / a) *
      (∫⁻ r in Ici a, ENNReal.ofReal (8 * ((1 + (r / a - 1) / 4) ^ 255)⁻¹)) ≤
        (1 / 2 : ℝ≥0∞) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  let L : ℝ → ℝ := fun r => 1 + (r / a - 1) / 4
  have hL : Monotone L := by
    intro s t h
    unfold L
    gcongr
  have hD (x : ℝ) (_ : x ∈ Ici a) : HasDerivWithinAt L (1 / a / 4) (Ici a) x :=
    (((((hasDerivAt_id' x).div_const a).sub_const 1).div_const 4).const_add 1).hasDerivWithinAt
  have hI : L '' Ici a = Ici 1 := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h₁ : L a = 1 := by simp [L, ha.ne']
      exact show 1 ≤ L r from h₁.ge.trans (hL hr)
    · intro hx
      change 1 ≤ x at hx
      refine ⟨a * (4 * (x - 1) + 1), ?_, ?_⟩
      · exact le_mul_of_one_le_right ha.le (by linarith)
      · unfold L
        rw [mul_div_cancel_left₀ _ ha.ne']
        ring
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((x ^ 255)⁻¹)
  have hchange := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (f' := fun _ => 1 / a / 4) measurableSet_Ici hD (hL.monotoneOn _) F
  rw [hI, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchange
  calc
    _ = ENNReal.ofReal 64 * (∫⁻ x in Ici (1 : ℝ), F x) := by
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchange, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      have h : 2 / a * 8 = 64 * (1 / a / 4) := by ring
      rw [h]
    _ ≤ _ := by
      unfold F
      rw [near_decay_integral, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_le_ofReal (by norm_num : (64 : ℝ) * (1 / 254) ≤ 1 / 2)).trans_eq
        (by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)

/-- Integration of the near-partner majorant costs at most half the loss
frequency at the incoming velocity. The estimate allows an infinite frequency. -/
theorem lintegral_near_partner (k : Kernel) (v : Vel) {f : Vel → ℝ}
    (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    (∫⁻ p, ENNReal.ofReal (f (postW v p.1 p.2.val) * ‖postW v p.1 p.2.val - v‖ ^ k.γ * 8 *
      ((1 + (‖v - p.1‖ / ‖postW v p.1 p.2.val - v‖ - 1) / 4) ^ 255)⁻¹) ∂collisionMeasure) ≤
        (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (f z * ‖v - z‖ ^ k.γ) := by
  let G (z : Vel) := ENNReal.ofReal (f z * ‖z - v‖ ^ k.γ)
  let R (a r : ℝ) := ENNReal.ofReal (8 * ((1 + (r / a - 1) / 4) ^ 255)⁻¹)
  have hG : Measurable G := by
    unfold G
    fun_prop
  have hR : Measurable (Function.uncurry R) := by
    unfold Function.uncurry R
    fun_prop
  calc
    _ = ∫⁻ p, G (postW v p.1 p.2.val) * R ‖postW v p.1 p.2.val - v‖ ‖v - p.1‖
        ∂collisionMeasure := by
      refine lintegral_congr fun p => ?_
      rw [mul_assoc (_ * _) 8, ENNReal.ofReal_mul
        (mul_nonneg (hn _) (Real.rpow_nonneg (norm_nonneg _) _))]
    _ = ∫⁻ z, G z * (ENNReal.ofReal (2 / ‖z - v‖) *
        ∫⁻ r in Ici ‖z - v‖, R ‖z - v‖ r) := lintegral_postW_radial v hG hR
    _ ≤ ∫⁻ z, G z * (1 / 2 : ℝ≥0∞) :=
      lintegral_mono fun z => mul_le_mul_right (near_partner_radial (norm_nonneg (z - v))) _
    _ = _ := by
      rw [lintegral_mul_const _ hG, mul_comm]
      congr 1
      refine lintegral_congr fun z => ?_
      unfold G
      rw [norm_sub_rev z v]

end BoltzmannBlowup
