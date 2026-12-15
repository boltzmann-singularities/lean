module

public import BoltzmannBlowup.Fluid.Classical.Zeroth

/-!
# A linear estimate at the highest differentiated order

Section 5, `eq:control`. In the differentiated collision product the two
orders sum to the output order. For positive output order one factor has
strictly lower order. The powers of the common spatial weight multiply
exactly, including in the loss term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- A bound on one derivative in a moving frame. -/
def Controlled (b : View) (f : Phase → ℝ) (W : Vel → ℝ) (m : ℕ) (A R : ℝ) : Prop :=
  ∀ w, ‖iteratedFDeriv ℝ m (b.pull f w) 0‖ ≤ A * R ^ m * W w

variable {ε T S C t A D R : ℝ} {F : Gas} {x : Vel} {m : ℕ} {b : View}

/-- Splitting orders between the two inputs, the highest bound need only
be applied on one input. -/
theorem split_product {f : Phase → ℝ} {W : Vel → ℝ}
    (hf : ContDiff ℝ ∞ f) (hm : 0 < m)
    (ha : ∀ i < m, Controlled b f W i A R)
    (hd : ∀ i ≤ m, Controlled b f W i D R)
    (d : Bool) (v : Vel) (p : CollisionSpace) :
    ‖iteratedFDeriv ℝ m (b.product d f v p) 0‖ ≤
      (2 ^ m * (A * D * R ^ m)) * term d W v p := by
  let u := first d v p
  let w := second d v p
  rw [mul_assoc (2 ^ m : ℝ)]
  apply product_bound (b.smooth_pull hf u) (b.smooth_pull hf w)
  intro i hi
  have he : R ^ m = R ^ i * R ^ (m-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
  change _ ≤ A * D * R ^ m * (W u * W w)
  rw [he]
  rcases hi.eq_or_lt with hi|hi
  · have hlow := ha (m-i) (by omega) w
    have hhigh := hd i hi.le u
    exact (mul_le_mul hhigh hlow (norm_nonneg _) ((norm_nonneg _).trans hhigh)).trans_eq
      (by ring)
  · have hlow := ha i hi u
    have hhigh := hd (m-i) (Nat.sub_le _ _) w
    exact (mul_le_mul hlow hhigh (norm_nonneg _) ((norm_nonneg _).trans hlow)).trans_eq
      (by ring)

namespace Estimates

variable (h : Estimates ε T S C) (hF : Slab S F)
include h hF

/-- The moving-frame derivative of one pair integral. -/
theorem pair_derivative (ht : t ∈ Icc 0 S) (hm : 0 < m)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (ha : ∀ i < m, Controlled b (Function.uncurry (F t)) (weight ε T t x) i A R)
    (hd : ∀ i ≤ m, Controlled b (Function.uncurry (F t)) (weight ε T t x) i D R)
    (d : Bool) (v : Vel) :
    ‖iteratedFDeriv ℝ m (b.average d (Function.uncurry (F t)) v) 0‖ ≤
      2 ^ m * (A * D * R ^ m) * (2 * (C * timeWeight T t * weight ε T t x v)) := by
  obtain ⟨hi,hp⟩ := h.strong ht x v d
  refine (hF.average_bound ht b d v m (hi.const_mul (2 ^ m * (A * D * R ^ m)))
    (split_product (hF.smooth t ht) hm ha hd d v)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- The moving-frame derivative of the signed source. -/
theorem source_derivative (ht : t ∈ Icc 0 S) (hm : 0 < m)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (ha : ∀ i < m, Controlled b (Function.uncurry (F t)) (weight ε T t x) i A R)
    (hd : ∀ i ≤ m, Controlled b (Function.uncurry (F t)) (weight ε T t x) i D R)
    (v : Vel) :
    ‖iteratedFDeriv ℝ m (b.pull (Function.uncurry (Mild.signed ε F t)) v) 0‖ ≤
      (ε ^ 2)⁻¹ * (4 * 2 ^ m * A * C) * D * R ^ m * timeWeight T t * weight ε T t x v := by
  have hplus := hF.average_smooth ht b true v
  have hminus := hF.average_smooth ht b false v
  have he : b.pull (Function.uncurry (Mild.signed ε F t)) v = (ε ^ 2)⁻¹ •
      (b.average true (Function.uncurry (F t)) v - b.average false (Function.uncurry (F t)) v) :=
    (b.pull_smul (ε ^ 2)⁻¹ (Function.uncurry (source F t)) v).trans
      (congrArg ((ε ^ 2)⁻¹ • ·) (b.pull_Q (Function.uncurry (F t)) v))
  have hs : ContDiff ℝ ∞
      (b.average true (Function.uncurry (F t)) v - b.average false (Function.uncurry (F t)) v) :=
    hplus.sub hminus
  rw [he, iteratedFDeriv_const_smul_apply (hs.of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by positivity),
    iteratedFDeriv_sub_apply (hplus.of_le (by simp)).contDiffAt (hminus.of_le (by simp)).contDiffAt]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (h.pair_derivative hF ht hm hA hD hR ha hd true v)
    (h.pair_derivative hF ht hm hA hD hR ha hd false v))) (by positivity)).trans_eq ?_
  ring

end Estimates

/-- Coefficient of the linear bound at derivative order `m`. -/
def multiplier (ε C : ℝ) (m : ℕ) (A : ℝ) := (ε ^ 2)⁻¹ * (4 * 2 ^ m * A * C)

/-- Nonnegativity of the derivative coefficient. -/
theorem multiplier_nonneg (ε : ℝ) (m : ℕ) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    0 ≤ multiplier ε C m A := by unfold multiplier; positivity

namespace Scheme

variable (a : Scheme ε T S F)

/-- The signed source of an iterate has the linear derivative estimate. -/
theorem rhs_derivative (h : Estimates ε T S C) (ht : t ∈ Icc 0 S) (n : ℕ)
    (hm : 0 < m) (hA : 0 ≤ A) (hD : A ≤ D) (hR : 0 ≤ R)
    (ha : ∀ i < m, Controlled b (Function.uncurry (a.P n t)) (weight ε T t x) i A R)
    (hd : Controlled b (Function.uncurry (a.P n t)) (weight ε T t x) m D R)
    (v : Vel) :
    ‖iteratedFDeriv ℝ m (b.pull (Function.uncurry (a.rhs n t)) v) 0‖ ≤
      multiplier ε C m A * D * R ^ m * timeWeight T t * weight ε T t x v := by
  refine h.source_derivative (a.input_slab n) ht hm hA (hA.trans hD) hR ?_ ?_ v
  · exact fun i hi w => (a.input_bound n i ht b w).trans (ha i hi w)
  · intro i hi w
    refine (a.input_bound n i ht b w).trans ?_
    rcases hi.eq_or_lt with rfl|hi
    · exact hd w
    exact (ha i hi w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (pow_nonneg hR _)) (weight_pos ..).le)

/-- Bound one derivative of an iterate by the free term and Duhamel term. -/
theorem derivative_add (n m : ℕ) (ht : t ∈ Icc 0 S) (b : View) (v : Vel) :
    ‖iteratedFDeriv ℝ m (b.pull (Function.uncurry (a.P (n+1) t)) v) 0‖ ≤
      ‖iteratedFDeriv ℝ m (b.pull (Function.uncurry (free ε (a.g (a.index n)) t)) v) 0‖ +
      ‖iteratedFDeriv ℝ m
        (b.pull (Function.uncurry (Mild.transportIntegral ε (a.rhs n) t)) v) 0‖ := by
  have hg := (a.data.rapid (a.index n)).free ε S
  have h₁ := b.smooth_pull (hg.smooth t ht) v
  have h₂ := b.smooth_pull (((a.rhs_slab n).transport ε).smooth t ht) v
  rw [a.advance]
  change ‖iteratedFDeriv ℝ m
    (b.pull (Function.uncurry (free ε (a.g (a.index n)) t) +
      Function.uncurry (Mild.transportIntegral ε (a.rhs n) t)) v) 0‖ ≤ _
  rw [b.pull_add, iteratedFDeriv_add_apply (h₁.of_le (by simp)).contDiffAt
    (h₂.of_le (by simp)).contDiffAt]
  exact norm_add_le _ _

end Scheme
end BoltzmannBlowup.Fluid.Classical
