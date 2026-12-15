module

public import BoltzmannBlowup.Fluid.Mild.Comparison

/-!
# Estimates for the two forcing terms in the remainder

Section 5, `eq:remainder`. The input weight W for the difference and
output weight R for the forcing need not coincide. The loss term uses
the eighth inverse velocity power of the regular background. Both
integral estimates can be added before the small enlargement parameter
is removed.
The main declarations are `PairBounds.forcing_le` and `PairBounds.signed_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- The eighth inverse power in the regular solution estimate. -/
def rapid : Gas := fun _ _ v => bracket v ^ (-(8 : ℝ))

/-- Bilinear and linear estimates for the forcing with prescribed input
and output weights. P is the weight used for the sum of solutions. -/
structure PairBounds (T U K : ℝ) (W P R : Gas) : Prop where
  /-- Positive common constant. -/
  pos : 0 < K
  /-- Velocity measurability of the difference weight. -/
  measurable : ∀ t x, Measurable (W t x)
  /-- Velocity measurability of the sum weight. -/
  measurable_sum : ∀ t x, Measurable (P t x)
  /-- Nonnegativity of the output weight. -/
  nonneg : ∀ t x v, 0 ≤ R t x v
  /-- The forcing weight is no larger than the original difference weight. -/
  le : ∀ t x v, R t x v ≤ W t x v
  /-- Gain from the two input weights. -/
  gain : ∀ t ∈ regularTimes T U, ∀ x v, Bound (W t x) (P t x) v
    (K * timeWeight T t * R t x v)
  /-- Product of the background bound and the mass of the difference weight. -/
  loss : ∀ t ∈ regularTimes T U, ∀ x v,
    IntegralBound volume (fun z => rapid t x v * W t x z)
      (K * timeWeight T t * R t x v)

variable {ε T U B C D K : ℝ} {W P R F G : Gas}

namespace PairBounds

/-- One may increase the common constant. -/
theorem enlarge (h : PairBounds T U K W P R) (hk : K ≤ D) :
    PairBounds T U D W P R := by
  refine ⟨h.pos.trans_le hk,h.measurable,h.measurable_sum,h.nonneg,h.le,?_,?_⟩
  · intro t ht x v
    exact (h.gain t ht x v).enlarge (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (timeWeight_nonneg _ _)) (h.nonneg _ _ _))
  · intro t ht x v
    exact (h.loss t ht x v).enlarge (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (timeWeight_nonneg _ _)) (h.nonneg _ _ _))

/-- The two estimates are additive in the pair of difference and forcing weights. -/
theorem combine {Y Z : Gas} {η : ℝ} (h : PairBounds T U K W P R)
    (g : PairBounds T U K Y P Z) (hη : 0 ≤ η) :
    PairBounds T U K (blend W Y η) P (blend R Z η) := by
  refine ⟨h.pos,fun t x => (h.measurable _ _).add ((g.measurable t x).const_mul η),
    h.measurable_sum,fun t x v => add_nonneg (h.nonneg _ _ _) (mul_nonneg hη (g.nonneg _ _ _)),
    fun t x v => add_le_add (h.le _ _ _) (mul_le_mul_of_nonneg_left (g.le _ _ _) hη),?_,?_⟩
  · intro t ht x v
    have hu := IntegralBound.const_mul (g.gain t ht x v) hη
    refine IntegralBound.enlarge (IntegralBound.add_of_le (h.gain t ht x v) hu
      (measurable_term (h.measurable t x) (h.measurable_sum t x) v) ?_) ?_
    · intro p
      simp only [QplusTerm, blend, add_mul, mul_assoc]
      exact abs_add_le _ _
    · exact le_of_eq (by unfold blend; ring)
  · intro t ht x v
    have hu := (g.loss t ht x v).const_mul hη
    refine IntegralBound.enlarge ((h.loss t ht x v).add_of_le hu
      ((h.measurable t x).const_mul _) ?_) ?_
    · intro z
      unfold blend
      rw [mul_add, mul_left_comm (rapid _ _ _) η]
      exact abs_add_le _ _
    · exact le_of_eq (by unfold blend; ring)

/-- Estimate the signed forcing in (5.4) at one time and position. -/
theorem forcing_le (h : PairBounds T U K W P R) (hB : 0 ≤ B)
    (hf : Control U P F B) (hg : Control U P G B) (hr : Control U rapid G B)
    {t : ℝ} (ht : t ∈ regularTimes T U) {x : Vel} {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ z, |F t x z - G t x z| ≤ a * W t x z) (v : Vel) :
    |forcing F G t x v| ≤ (3 * B * K) * a * timeWeight T t * R t x v := by
  have hp := ((h.gain t ht x v).dom (F := (F - G) t x) (G := (F + G) t x)
    ha (add_nonneg hB hB) hl (add_control (hf t ht.1 x) (hg t ht.1 x))).abs_le
  have hloss : |G t x v * rho (F - G) t x| ≤ B * a * (K * timeWeight T t * R t x v) := by
    unfold rho mass
    rw [← integral_const_mul]
    refine ((h.loss t ht x v).dom (mul_nonneg hB ha) ?_).abs_le
    intro z
    rw [abs_mul, mul_mul_mul_comm B a]
    exact mul_le_mul (hr t ht.1 x v) (hl z) (abs_nonneg _)
      ((abs_nonneg _).trans (hr t ht.1 x v))
  exact (abs_sub _ _).trans ((add_le_add hp hloss).trans_eq (by ring))

/-- The signed difference equation maps the difference weight into itself. -/
theorem signed_le (h : PairBounds T U K W P R) (k : KernelBounds ε T U C)
    (hB : 0 ≤ B) (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    (hfp : Control U P F B) (hgp : Control U P G B) (hr : Control U rapid G B)
    {t : ℝ} (ht : t ∈ regularTimes T U) {x : Vel} {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ z, |F t x z - G t x z| ≤ a * W t x z) (v : Vel) :
    |signed ε F t x v - signed ε G t x v| ≤
      ((ε ^ 2)⁻¹ * (3 * B * K + B * C)) * a * timeWeight T t * W t x v := by
  have hK := h.pos
  have hk := timeWeight_nonneg T t
  have hs := (h.forcing_le hB hfp hgp hr ht ha hl v).trans
    (mul_le_mul_of_nonneg_left (h.le _ _ _) (by positivity))
  have hm : |rho F t x| ≤ B * (C * timeWeight T t) := (k.number hB hf ht x).abs_le
  have hb := mul_le_mul (hl v) hm (abs_nonneg _) ((abs_nonneg _).trans (hl v))
  rw [← abs_mul] at hb
  rw [k.signed_sub hB hf hg ht x v, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hs hb))
    (by positivity)).trans_eq (by ring)

end PairBounds

end BoltzmannBlowup.Fluid.Mild
