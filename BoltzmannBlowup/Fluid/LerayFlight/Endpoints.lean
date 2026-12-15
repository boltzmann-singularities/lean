module

public import BoltzmannBlowup.Fluid.LerayFlight.Regularize

/-!
# Controlling the two ends of a flight

In Remark 4 (`sec:conclude`), the square-root fluctuations need not be
uniformly bounded. A small entropy cost suffices to clip the change
along a flight and to regularise both square roots at vacuum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open LerayEntropy

variable {κ ε η a b B : ℝ}

/-- Smoothing error before subtracting its equilibrium value. -/
theorem smooth_error (hκ : 0 < κ) (v : Vel) (ha : 0 ≤ a) :
    Real.sqrt a ≤ smoothed κ v a ∧ smoothed κ v a ≤
      Real.sqrt a + Real.sqrt κ * sqrtM v := by
  have hm := M_pos v
  have hs := sqrtM_pos v
  refine ⟨Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hκ.le hm.le)),
    Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [add_sq,mul_pow,Real.sq_sqrt hκ.le,Real.sq_sqrt ha,sqrtM_sq]
  linarith only [show 0 ≤ 2 * Real.sqrt a * (Real.sqrt κ * sqrtM v) from by positivity]

/-- Smoothing error after subtracting the equilibrium value. -/
def offset (κ : ℝ) (v : Vel) (a : ℝ) :=
  (Real.sqrt a - sqrtM v) - (smoothed κ v a - smoothed κ v (M v))

/-- Subtracting the equilibrium value makes the smoothing error small
relative to the size of the fluctuation, including at vacuum. -/
theorem offset_bound (hκ : 0 < κ) (v : Vel) (ha : 0 ≤ a) :
    |offset κ v a| ≤ |Real.sqrt a - sqrtM v| * (2 * Real.sqrt κ) := by
  have hm := M_pos v
  have hs := sqrtM_pos v
  obtain ⟨ha₁,ha₂⟩ := smooth_error hκ v ha
  obtain ⟨hm₁,hm₂⟩ := smooth_error hκ v hm.le
  change sqrtM v ≤ _ at hm₁
  change _ ≤ sqrtM v + _ at hm₂
  let d := smoothed κ v a + smoothed κ v (M v)
  have hd : 0 < d := by unfold d; linarith only [hs,ha₁,hm₁,Real.sqrt_nonneg a]
  have hp : sqrtM v ≤ d := by unfold d; linarith only [ha₁,hm₁,Real.sqrt_nonneg a]
  have he : offset κ v a * d =
      (Real.sqrt a - sqrtM v) * (d - (Real.sqrt a + sqrtM v)) := by
    have ea : (smoothed κ v a)^2 = κ*M v+a :=
      Real.sq_sqrt (by positivity)
    have em : (smoothed κ v (M v))^2 = κ*M v+M v :=
      Real.sq_sqrt (by positivity)
    unfold offset d
    nlinarith only [ea,em,Real.sq_sqrt ha,sqrtM_sq v]
  have hb : |d - (Real.sqrt a + sqrtM v)| ≤ (2 * Real.sqrt κ) * d := by
    have h := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg κ)
    unfold d at *
    rw [abs_of_nonneg (by linarith only [ha₁,hm₁])]
    linarith only [ha₂,hm₂,h]
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [← abs_of_pos hd,← abs_mul,he,abs_mul,abs_of_pos hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- The relative entropy pays for the square of the regularisation error. -/
theorem offset_sq (hκ : 0 < κ) (hη : 12 * κ ≤ η) (v : Vel) (ha : 0 ≤ a) :
    3 * offset κ v a ^ 2 ≤ η * entropyTerm v a := by
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (offset_bound hκ v ha) 2) (by norm_num : (0:ℝ) ≤ 3)
  rw [mul_pow, mul_pow, sq_abs,sq_abs,Real.sq_sqrt hκ.le] at hs
  have h := mul_le_mul hη (sqrt_entropy v ha) (sq_nonneg _) (by linarith only [hκ,hη])
  linarith only [hs,h]

private theorem three_sq (a b c : ℝ) :
    (a+b-c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]

/-- With a suitable threshold, clipping the regularised change only
costs a small multiple of the entropy at the endpoints. -/
theorem clipped (hκ : 0 < κ) (hη : 12 * κ ≤ η) :
    ∃ B > (0:ℝ), ∀ v a b, 0 ≤ a → 0 ≤ b →
      (Real.sqrt b - Real.sqrt a)^2 ≤
        3 * min |smoothed κ v b - smoothed κ v a| B ^ 2 +
          η * (entropyTerm v a + entropyTerm v b) := by
  have he : 0 < η := by linarith only [hκ,hη]
  obtain ⟨A,hA,hL⟩ := Renormalized.large_amplitude he
  let B := Real.sqrt (κ+A)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun v a b ha hb => ?_⟩
  by_cases h : A ≤ max a b
  · have hc : (Real.sqrt b - Real.sqrt a)^2 ≤ max a b := by
      rw [← Real.sq_sqrt (show 0 ≤ max a b from ha.trans (le_max_left _ _))]
      apply sq_le_sq'
      · linarith only [Real.sqrt_le_sqrt (le_max_left a b),Real.sqrt_nonneg b]
      · exact (sub_le_self _ (Real.sqrt_nonneg a)).trans (Real.sqrt_le_sqrt (le_max_right _ _))
    refine hc.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    have hl := hL v _ h
    rcases max_choice a b with eq | eq
    · rw [eq] at hl ⊢
      exact hl.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        ((sq_nonneg _).trans (sqrt_entropy v hb))) he.le)
    · rw [eq] at hl ⊢
      exact hl.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        ((sq_nonneg _).trans (sqrt_entropy v ha))) he.le)
  have hs {c : ℝ} (hc : c ≤ max a b) : smoothed κ v c ≤ B := by
    apply Real.sqrt_le_sqrt
    have hm := mul_le_mul_of_nonneg_left (Renormalized.maxwell_le_one v) hκ.le
    linarith only [hm,hc,lt_of_not_ge h]
  have heq : |smoothed κ v b - smoothed κ v a| ≤ B := by
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ (Real.sqrt_nonneg _)).trans (hs (le_max_right _ _)),
      (sub_le_self _ (Real.sqrt_nonneg _)).trans (hs (le_max_left _ _))⟩
  rw [min_eq_left heq,sq_abs]
  have hsum := three_sq (offset κ v b) (smoothed κ v b - smoothed κ v a) (offset κ v a)
  have hid : offset κ v b + (smoothed κ v b - smoothed κ v a) - offset κ v a =
      Real.sqrt b - Real.sqrt a := by unfold offset; ring
  rw [hid] at hsum
  linarith only [hsum,offset_sq hκ hη v ha,offset_sq hκ hη v hb]

/-- The bounded nonnegative change in the regularised square-root fluctuation. -/
def cap (ε κ B : ℝ) (v : Vel) (a b : ℝ) :=
  min |smoothed κ v b - smoothed κ v a| B / ε

/-- Pointwise bounds for the clipped change. -/
theorem cap_bounds (hε : 0 < ε) (hB : 0 < B) (κ : ℝ) (v : Vel) (a b : ℝ) :
    cap ε κ B v a b ∈ Icc 0 (B / ε) := by
  unfold cap
  exact ⟨by positivity,div_le_div_of_nonneg_right (min_le_right _ _) hε.le⟩

/-- Endpoint estimate in physical units for every positive Knudsen number. -/
theorem endpoints (hκ : 0 < κ) (hη : 12 * κ ≤ η) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ v a b, 0 ≤ a → 0 ≤ b →
      ((Real.sqrt b - sqrtM v) / ε - (Real.sqrt a - sqrtM v) / ε)^2 ≤
        3 * cap ε κ B v a b ^ 2 + η * ((entropyTerm v a + entropyTerm v b) / ε^2) := by
  obtain ⟨B,hB,h⟩ := clipped hκ hη
  refine ⟨B,hB,fun ε hε v a b ha hb => ?_⟩
  rw [← sub_div,sub_sub_sub_cancel_right,div_pow,cap,div_pow,
    ← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (h v a b ha hb) (sq_nonneg _)

end BoltzmannBlowup.Fluid.LerayFlight
