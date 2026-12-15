module

public import BoltzmannBlowup.Fluid.Gain.Integral

/-!
# The gain in the two speed orderings

Section 4, `eq:gain`. The definitions `Bound` and `OrderedBound` concern
the absolute integrals defining the gain and its restriction. Theorem
`Bound.of_ordered` uses the antipodal symmetry to recover the full
estimate. The speed equality can be included in both upper bounds.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Gain

/-- The integrand restricted to the ordering with the first input faster. -/
def orderedTerm (f g : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  if ‖postW v p.1 p.2.val‖ ≤ ‖postV v p.1 p.2.val‖ then QplusTerm f g v p else 0

/-- The restricted gain in the final estimate of (4.1). -/
def orderedGain (f g : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ p, orderedTerm f g v p ∂collisionMeasure

/-- Absolute integral bound on the full gain. -/
def Bound (f g : Vel → ℝ) (v : Vel) (B : ℝ) : Prop :=
  IntegralBound collisionMeasure (QplusTerm f g v) B

/-- Absolute integral bound with the first input faster. -/
def OrderedBound (f g : Vel → ℝ) (v : Vel) (B : ℝ) : Prop :=
  IntegralBound collisionMeasure (orderedTerm f g v) B

variable {f g F G : Vel → ℝ} {v : Vel} {A B a b : ℝ}

/-- The gain integrand is measurable for measurable slices. -/
theorem measurable_term (hf : Measurable f) (hg : Measurable g) (v : Vel) :
    Measurable (QplusTerm f g v) := by
  unfold QplusTerm postV postW
  fun_prop

/-- Measurability with the speed restriction. -/
theorem measurable_ordered (hf : Measurable f) (hg : Measurable g) (v : Vel) :
    Measurable (orderedTerm f g v) := by
  unfold orderedTerm
  refine Measurable.ite ?_ (measurable_term hf hg v) measurable_const
  unfold postW postV
  exact measurableSet_le (by fun_prop) (by fun_prop)

private theorem term_dom (hF : ∀ u, |F u| ≤ a * f u) (hG : ∀ z, |G z| ≤ b * g z)
    (v : Vel) (p : CollisionSpace) :
    |QplusTerm F G v p| ≤ a * b * QplusTerm f g v p := by
  unfold QplusTerm
  rw [abs_mul, mul_mul_mul_comm a b]
  exact mul_le_mul (hF _) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hF _))

namespace OrderedBound

/-- Absolute convergence of the restricted gain. -/
theorem integrable (h : OrderedBound f g v B) (hf : Measurable f) (hg : Measurable g) :
    Integrable (orderedTerm f g v) collisionMeasure :=
  IntegralBound.integrable h (measurable_ordered hf hg v)

/-- Bound for the signed restricted gain. -/
theorem abs_le (h : OrderedBound f g v B) : |orderedGain f g v| ≤ B :=
  IntegralBound.abs_le h

/-- Pointwise weighted estimates for the two inputs pass to the restricted gain. -/
theorem dom (h : OrderedBound f g v B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ u, |F u| ≤ a * f u) (hG : ∀ z, |G z| ≤ b * g z) :
    OrderedBound F G v (a * b * B) := by
  refine IntegralBound.dom h (mul_nonneg ha hb) fun p => ?_
  unfold orderedTerm
  split
  · exact term_dom hF hG v p
  · simp

/-- Increase the constant in a restricted bound. -/
theorem enlarge (h : OrderedBound f g v A) (hab : A ≤ B) : OrderedBound f g v B :=
  IntegralBound.enlarge h hab

/-- Apply a pointwise comparison on the ordered region. -/
theorem mono (h : OrderedBound f g v B)
    (hfg : ∀ p : CollisionSpace, ‖postW v p.1 p.2.val‖ ≤ ‖postV v p.1 p.2.val‖ →
      |QplusTerm F G v p| ≤ QplusTerm f g v p) : OrderedBound F G v B := by
  refine IntegralBound.mono h fun p => ?_
  unfold orderedTerm
  split
  · exact hfg p ‹_›
  · simp

/-- Add contributions from the faster input. -/
theorem add_left (h : OrderedBound f g v A) (k : OrderedBound F g v B)
    (hf : Measurable f) (hg : Measurable g) :
    OrderedBound (fun u => f u + F u) g v (A + B) := by
  refine IntegralBound.add_of_le h k (measurable_ordered hf hg v) fun p => ?_
  unfold orderedTerm QplusTerm
  split
  · rw [add_mul]
    exact abs_add_le _ _
  · simp

/-- Add contributions from the slower input. -/
theorem add_right (h : OrderedBound f g v A) (k : OrderedBound f G v B)
    (hf : Measurable f) (hg : Measurable g) :
    OrderedBound f (fun z => g z + G z) v (A + B) := by
  refine IntegralBound.add_of_le h k (measurable_ordered hf hg v) fun p => ?_
  unfold orderedTerm QplusTerm
  split
  · rw [mul_add]
    exact abs_add_le _ _
  · simp

end OrderedBound

namespace Bound

/-- Absolute convergence of the gain for measurable slices. -/
theorem integrable (h : Bound f g v B) (hf : Measurable f) (hg : Measurable g) :
    Integrable (QplusTerm f g v) collisionMeasure :=
  IntegralBound.integrable h (measurable_term hf hg v)

/-- Bound for the signed gain. -/
theorem abs_le (h : Bound f g v B) : |Qplus f g v| ≤ B :=
  IntegralBound.abs_le h

/-- Pointwise weighted estimates for the two inputs pass to the full gain. -/
theorem dom (h : Bound f g v B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ u, |F u| ≤ a * f u) (hG : ∀ z, |G z| ≤ b * g z) :
    Bound F G v (a * b * B) :=
  IntegralBound.dom h (mul_nonneg ha hb) (term_dom hF hG v)

/-- Increase the constant in a gain bound. -/
theorem enlarge (h : Bound f g v A) (hab : A ≤ B) : Bound f g v B :=
  IntegralBound.enlarge h hab

/-- Swap the two estimates by the antipodal transformation of the sphere. -/
theorem swap (h : Bound f g v B) (hf : Measurable f) (hg : Measurable g) :
    Bound g f v B := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  refine IntegralBound.mono_ae (IntegralBound.comp h hp (measurable_term hf hg v))
    (ae_of_all _ fun p => ?_)
  change |QplusTerm g f v p| ≤ |QplusTerm f g v (p.1, -p.2)|
  simp only [QplusTerm, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
  rw [mul_comm (g _)]

/-- Recombine speed orderings, bounding the overlap on the equality set twice. -/
theorem of_ordered (h : OrderedBound f g v A) (k : OrderedBound g f v B)
    (hf : Measurable f) (hg : Measurable g) : Bound f g v (A + B) := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  refine IntegralBound.add_of_le h (IntegralBound.comp k hp (measurable_ordered hg hf v))
    (measurable_ordered hf hg v) fun p => ?_
  change |QplusTerm f g v p| ≤ |orderedTerm f g v p| + |orderedTerm g f v (p.1, -p.2)|
  have hV : postV v p.1 (-p.2).val = postW v p.1 p.2.val := by
    simp only [coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg]
  have hW : postW v p.1 (-p.2).val = postV v p.1 p.2.val := by
    simp only [coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
  unfold orderedTerm
  rcases le_total ‖postW v p.1 p.2.val‖ ‖postV v p.1 p.2.val‖ with hz | hu
  · rw [ite_eq_left hz]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    simp only [QplusTerm, hV, hW, ite_eq_left hu, mul_comm (g _), le_refl]

end Bound

end BoltzmannBlowup.Fluid.Gain
