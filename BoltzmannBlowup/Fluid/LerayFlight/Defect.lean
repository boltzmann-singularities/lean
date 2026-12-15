module

public import BoltzmannBlowup.Fluid.LerayFlight.Triangle

/-!
# Time cancellation on one subinterval

For a static acoustic pair and its image by the acoustic generator,
Remark 4 (`sec:conclude`) requires cancellation of the time integral
of the product of the two pairings. On each subinterval the source
error costs its mass times the interval length. All other terms are
small with the Knudsen number.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

/-- Two scalar moments coupled by a fast balance with finite defect. -/
structure Defect (U ε δ B : ℝ) (X Y E : ℝ → ℝ) : Prop where
  /-- Time scale. -/
  pos : 0 < ε
  /-- Common bound. -/
  bound : 0 < B
  /-- Small endpoint defect. -/
  edge : δ ∈ Icc 0 B
  /-- The first moment is bounded on every slice. -/
  x_bound : ∀ t ∈ Icc 0 U, |X t| ≤ B
  /-- The second moment is bounded on every slice. -/
  y_bound : ∀ t ∈ Icc 0 U, |Y t| ≤ B
  /-- Time integrability. -/
  y_int : IntegrableOn Y (Icc 0 U)
  /-- Product integrability. -/
  product : IntegrableOn (fun t => X t * Y t) (Icc 0 U)
  /-- Nonnegative defect. -/
  nonneg : ∀ r, 0 ≤ E r
  /-- Integrable in time. -/
  int : IntegrableOn E (Icc 0 U)
  /-- Bound for the total error on the observation interval. -/
  cost : (∫ r in Icc 0 U, E r) ≤ B
  /-- Static acoustic estimate. -/
  static : ∀ a ∈ Icc 0 U, ∀ b ∈ Icc 0 U, a ≤ b →
    |X b - X a - ε⁻¹ * ∫ r in Icc a b, Y r| ≤ δ + ∫ r in Icc a b, E r

variable {U ε δ B a b : ℝ} {X Y E : ℝ → ℝ}

namespace Defect

/-- The primitive of the second pairing is uniformly small. -/
theorem flux (h : Defect U ε δ B X Y E) (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) (hab : a ≤ b) :
    |∫ r in Icc a b, Y r| ≤ ε * (4*B) := by
  let y := ∫ r in Icc a b, Y r
  have hl : (∫ r in Icc a b, E r) ≤ B :=
    (integral_mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc ha.1 hb.2))
      (ae_of_all _ h.nonneg) h.int.integrable).trans h.cost
  have hc := abs_le.mp (h.static _ ha _ hb hab)
  have hx := abs_le.mp (h.x_bound _ ha)
  have hz := abs_le.mp (h.x_bound _ hb)
  have hv : |ε⁻¹ * y| ≤ 4*B := by
    apply abs_le.mpr
    unfold y
    constructor <;> linarith only [hx.1,hx.2,hz.1,hz.2,h.edge.2,hl,hc.1,hc.2]
  rw [abs_mul,abs_of_pos (inv_pos.mpr h.pos)] at hv
  exact (inv_mul_le_iff₀ h.pos).mp hv

private theorem leading (h : Defect U ε δ B X Y E)
    (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) (hab : a ≤ b) :
    |X a * (∫ r in Icc a b, Y r) + ε⁻¹ * ((∫ r in Icc a b, Y r)^2 / 2)| ≤
      ε * (12*B^2) := by
  let y := ∫ r in Icc a b, Y r
  have h₁ := h.flux ha hb hab
  have h₂ : |ε⁻¹ * (y^2 / 2)| ≤ ε * (8*B^2) := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h.pos.le) (div_nonneg (sq_nonneg _) zero_le_two)),
      inv_mul_le_iff₀ h.pos]
    have hs := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at hs
    unfold y
    linarith only [hs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul (h.x_bound _ ha) h₁ (abs_nonneg _) h.bound.le) h₂).trans_eq ?_
  ring

/-- Cancellation on one subinterval without differentiating either
of the two moments. -/
theorem local_bound (h : Defect U ε δ B X Y E)
    (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) (hab : a ≤ b) :
    |∫ t in Icc a b, X t * Y t| ≤ ε * (12*B^2) +
      (b-a) * ((δ + ∫ t in Icc a b, E t) * B) := by
  have hs := Icc_subset_Icc ha.1 hb.2
  have hi := h.y_int.mono_set hs
  obtain ⟨hp,he⟩ := primitive_product hi
  let D (t : ℝ) := X t * Y t -
    (X a * Y t + ε⁻¹ * ((∫ r in Icc a t, Y r) * Y t))
  have hj : Integrable (fun t => X a * Y t + ε⁻¹ * ((∫ r in Icc a t, Y r) * Y t))
      (volume.restrict (Icc a b)) := (hi.integrable.const_mul (X a)).add (hp.integrable.const_mul ε⁻¹)
  have hd : IntegrableOn D (Icc a b) := ((h.product.mono_set hs).integrable.sub hj)
  have heq : (∫ t in Icc a b, X t * Y t) =
      X a * (∫ r in Icc a b, Y r) + ε⁻¹ * ((∫ r in Icc a b, Y r)^2 / 2) +
        ∫ t in Icc a b, D t := by
    unfold D
    rw [integral_sub (h.product.mono_set hs).integrable hj,
      integral_add (hi.integrable.const_mul _) (hp.integrable.const_mul _),
      integral_const_mul,integral_const_mul,he]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add (h.leading ha hb hab) ?_)
  have hc : IntegrableOn (fun _ : ℝ => (δ + ∫ r in Icc a b, E r)*B) (Icc a b) :=
    integrable_const _
  refine abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on hd.integrable.abs hc measurableSet_Icc ?_).trans_eq ?_)
  · intro t ht
    have hh := h.static a ha t (hs ht) ht.1
    have hh' := integral_mono_measure
      (Measure.restrict_mono_set _ (Icc_subset_Icc (le_refl a) ht.2))
      (ae_of_all _ h.nonneg) (h.int.mono_set hs).integrable
    have hid : D t = (X t - X a - ε⁻¹ * (∫ r in Icc a t, Y r)) * Y t := by
      unfold D
      ring
    rw [hid,abs_mul]
    exact mul_le_mul (hh.trans (add_le_add le_rfl hh')) (h.y_bound _ (hs ht))
      (abs_nonneg _) (add_nonneg h.edge.1 (integral_nonneg h.nonneg))
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]

end Defect


end BoltzmannBlowup.Fluid.LerayFlight
