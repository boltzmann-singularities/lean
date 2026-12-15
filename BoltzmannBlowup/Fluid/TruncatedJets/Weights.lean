module

public import BoltzmannBlowup.Fluid.TruncatedJets.Polynomial

/-!
# A cutoff in position with uniform flight and collision estimates

§5.2, `eq:control`. The factor max(min(R,X),V) controls the phase radius as R grows.
Multiplying its inverse powers by a fixed integrable velocity weight
allows a direct comparison at one x with two polynomial velocity tails.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- The phase radius with only the spatial part capped. -/
def size (R : ℝ) (x v : Vel) : ℝ := max (min R (bracket x)) (bracket v)

/-- Auxiliary weight used before removing the spatial cutoff. -/
def weight (k : ℕ) (R : ℝ) : Gas := fun _ x v => tail 4 v / size R x v ^ k

/-- The phase radius dominates one. -/
theorem size_one (R : ℝ) (x v : Vel) : 1 ≤ size R x v :=
  (bracket_one v).trans (le_max_right _ _)

/-- Positivity of the capped weight. -/
theorem weight_pos (k : ℕ) (R t : ℝ) (x v : Vel) : 0 < weight k R t x v :=
  div_pos (tail_pos _ _) (pow_pos (zero_lt_one.trans_le (size_one _ _ _)) _)

private theorem shifted {ε U : ℝ} (hε : 0 < ε) {t s : ℝ}
    (ht : t ∈ Icc 0 U) (hs : s ∈ Icc 0 t) (R : ℝ) (x v : Vel) :
    size R x v ≤ (2 + U/ε) * size R (freeX ε (s - t) x v) v := by
  let y := freeX ε (s - t) x v
  have he : freeX ε (t - s) y v = x := by
    dsimp [y]
    rw [Mild.freeX_add, show t - s + (s - t) = 0 by ring, Mild.freeX_zero]
  have hu := ht.1.trans ht.2
  have h₁ := size_one R y v
  have hv : bracket v ≤ size R y v := le_max_right _ _
  have hh : size R y v ≤ (2 + U/ε) * size R y v :=
    le_mul_of_one_le_left (zero_le_one.trans h₁)
      (le_add_of_le_of_nonneg (by norm_num) (div_nonneg hu hε.le))
  refine max_le ?_ (hv.trans hh)
  rcases le_total R (bracket y) with hy|hy
  · refine (min_le_left _ _).trans (le_trans ?_ hh)
    unfold size
    rw [min_eq_left hy]
    exact le_max_left _ _
  · have hy' : ‖y‖ ≤ size R y v := by
      unfold size
      rw [min_eq_right hy]
      exact (norm_le_bracket _).trans (le_max_left _ _)
    have hx := norm_add_le y (((t - s) / ε) • v)
    change ‖freeX ε (t - s) y v‖ ≤ _ at hx
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr hs.2) hε.le)] at hx
    have ha := mul_le_mul (div_le_div_of_nonneg_right
      ((sub_le_self _ hs.1).trans ht.2) hε.le) ((norm_le_bracket _).trans hv)
      (norm_nonneg v) (div_nonneg hu hε.le)
    exact (min_le_right _ _).trans ((bracket_le_norm x).trans ((add_le_add h₁
      (hx.trans (add_le_add hy' ha))).trans_eq (by ring)))

/-- Comparability along every free flight in the slab, uniformly in the cap. -/
theorem weight_flight {ε U : ℝ} (hε : 0 < ε) (hu : 0 ≤ U) (k : ℕ) (R : ℝ) :
    Mild.FlightWeight ε U ((2 + U/ε)^k) (weight k R) := by
  refine ⟨by positivity, fun t _ x v => (weight_pos k R t x v).le, ?_⟩
  intro t ht s hs x v
  have hy := zero_lt_one.trans_le (size_one R (freeX ε (s - t) x v) v)
  have hx := zero_lt_one.trans_le (size_one R x v)
  unfold weight
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (tail 4 v),
    mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (shifted hε ht hs R x v) k)
    (tail_pos _ _).le

/-- The high velocity tail with no spatial factor controls the auxiliary weight.
This estimate allows a preliminary bound depending on R. -/
theorem finite_weight {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (t : ℝ) (x v : Vel) :
    tail (k + 4) v ≤ R ^ k * weight k R t x v := by
  have h : size R x v ≤ R * bracket v :=
    max_le ((min_le_left _ _).trans
      (le_mul_of_one_le_right (zero_le_one.trans hR) (bracket_one _)))
      (le_mul_of_one_le_left (bracket_pos v).le hR)
  have hs := zero_lt_one.trans_le (size_one R x v)
  have hv := bracket_pos v
  unfold weight tail
  rw [pow_add, mul_inv_rev, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc,
    mul_comm (R ^ k)]
  have hh := pow_le_pow_left₀ hs.le h k
  rw [mul_pow] at hh
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity)).mpr
    (hh.trans_eq (mul_comm _ _))) (by positivity)

private theorem velocity_tail (k : ℕ) (v : Vel) :
    tail (k + 4) v = tail 4 v / bracket v ^ k := by
  rw [tail, tail, pow_add, mul_inv_rev, div_eq_mul_inv]

private theorem low_bound {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (t : ℝ) (x v : Vel) :
    weight k R t x v ≤ (min R (bracket x) ^ k)⁻¹ * tail 4 v := by
  have hp := zero_lt_one.trans_le (le_min hR (bracket_one x))
  rw [weight, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (tail_pos _ _).le (pow_pos hp _)
    (pow_le_pow_left₀ hp.le (le_max_left _ _) k)

private theorem high_bound (k : ℕ) (R t : ℝ) (x v : Vel) :
    weight k R t x v ≤ tail (k + 4) v := by
  rw [weight, velocity_tail k v]
  exact div_le_div_of_nonneg_left (tail_pos _ _).le (pow_pos (bracket_pos v) _)
    (pow_le_pow_left₀ (bracket_pos v).le (le_max_right _ _) k)

/-- A bound in the strong tail implies bounds in both component weights. -/
theorem weak_tail {B : ℝ} {f : Vel → ℝ} {k : ℕ} (hB : 0 ≤ B)
    (hf : ∀ v, |f v| ≤ B * tail (k + 4) v) (v : Vel) : |f v| ≤ B * tail 4 v :=
  (hf v).trans (mul_le_mul_of_nonneg_left (tail_anti (by omega) _) hB)

/-- Lipschitz estimate in the capped phase weight with constants independent of R.
For slow output velocity one uses order four and pays the capped spatial factor.
For fast output velocity one uses the full polynomial order. -/
theorem weight_lip {ε B A C : ℝ} {k : ℕ} (hB : 0 ≤ B) (ha : Lip ε B A (tail 4))
    (hc : Lip ε B C (tail (k + 4))) {R : ℝ} (hR : 1 ≤ R)
    {f g : Vel → ℝ} {D : ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ v, |f v| ≤ B * tail (k + 4) v) (hg : ∀ v, |g v| ≤ B * tail (k + 4) v)
    (hD : 0 ≤ D) {x : Vel} {t : ℝ} (hd : ∀ v, |f v - g v| ≤ D * weight k R t x v) (v : Vel) :
    |(ε ^ 2)⁻¹ * Q f f v - (ε ^ 2)⁻¹ * Q g g v| ≤ max A C * D * weight k R t x v := by
  rcases le_total (bracket v) (min R (bracket x)) with h|h
  · have hp := zero_lt_one.trans_le (le_min hR (bracket_one x))
    have he := ha mf mg (weak_tail hB hf) (weak_tail hB hg)
      (mul_nonneg hD (inv_nonneg.mpr (pow_pos hp k).le))
      (fun z => (hd z).trans ((mul_le_mul_of_nonneg_left (low_bound hR k t x z) hD).trans_eq
        (mul_assoc _ _ _).symm)) v
    refine he.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A C) hD)
        (weight_pos _ _ _ _ _).le))
    rw [weight, size, max_eq_left h, div_eq_mul_inv]
    ring
  · refine (hc mf mg hf hg hD
      (fun z => (hd z).trans (mul_le_mul_of_nonneg_left (high_bound k R t x z) hD)) v).trans ?_
    rw [weight, size, max_eq_right h, ← velocity_tail]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A C) hD)
      (tail_pos _ _).le

end BoltzmannBlowup.Fluid.TruncatedJets
