module

public import BoltzmannSoft.Plane.Mild.Map

/-!
# The solution operator on the data in the envelope

The map (2.4), `eq:map`, is run from zero also for general continuous
initial data satisfying the Gaussian bound on the weighted ball.
`solutionFor` is its pointwise limit. `AdmissibleDatum.solution`
proves the fixed point identity, `IsPositiveSolution.picard_gap`
gives the uniform error, and `IsPositiveSolution.bounds` proves
(2.5), `eq:approx`, on the continuation interval.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Plane

/-- Pointwise Picard limit for a given initial profile. -/
def solutionFor (k : Kernel) (a : Vel → Vel → ℝ) : Gas := fun t x v =>
  limUnder atTop (fun n => picard (positiveMap k a) n t x v)

variable {k : Kernel} {d : ℝ} {a : Vel → Vel → ℝ} {f : Gas}

/-- Convergence at every point and the fixed point identity on the Borel ball. -/
theorem AdmissibleDatum.limit (ha : AdmissibleDatum k d a)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    IsPositiveSolution k d a (solutionFor k a) ∧
      ∀ t x v, Tendsto (fun n => picard (positiveMap k a) n t x v) atTop
        (𝓝 (solutionFor k a t x v)) := by
  obtain ⟨g,hb,he,hp,-⟩ := weighted_iteration k (by positivity : 0 ≤ 2 * d)
    (positiveMap k a) (positiveMap_ball ha hd hs) (positiveMap_contract ha hd hs)
  have heq : solutionFor k a = g := funext fun t => funext fun x => funext fun v =>
    (hp t x v).limUnder_eq
  rw [heq]
  exact ⟨⟨hb,he⟩,hp⟩

/-- The solution in the envelope is a fixed point for the original positive map. -/
theorem AdmissibleDatum.solution (ha : AdmissibleDatum k d a)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    IsPositiveSolution k d a (solutionFor k a) := (ha.limit hd hs).1

/-- The positive iteration approaches every fixed point at a uniform geometric rate. -/
theorem IsPositiveSolution.picard_gap (hf : IsPositiveSolution k d a f)
    (ha : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (n : ℕ) :
    GasGap k (2 * d * (1 / 2) ^ n) (picard (positiveMap k a) n) f := by
  induction n with
  | zero =>
    intro t x v
    rw [picard, zero_sub, abs_neg, abs_of_nonneg (hf.1.nonneg t x v), pow_zero, mul_one]
    exact hf.1.le t x v
  | succ n ih =>
    have h := positiveMap_contract ha hd hs _ _ (positiveMap_picard_ball ha hd hs n)
      hf.1 _ (by positivity) ih
    rw [hf.2] at h
    rw [picard, show 2 * d * (1 / 2 : ℝ) ^ (n + 1) = 2 * d * (1 / 2) ^ n / 2 by ring]
    exact h

/-- Evaluate the damped identity at every admissible time. -/
theorem IsPositiveSolution.eq (hf : IsPositiveSolution k d a f) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    f t x v = attenuation k f 0 t x v * a (x - t • v) v + integratedGain k f t x v := by
  calc
    f t x v = positiveMap k a f t x v := by rw [hf.2]
    _ = _ := ite_eq_left ⟨ht, hT⟩

/-- Nonnegative gain and the integrated loss bound give the two barriers. -/
theorem IsPositiveSolution.bounds (hf : IsPositiveSolution k d a f)
    (ha : AdmissibleDatum k d a) {t : ℝ} (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    Real.exp (-(SmallData.lineConstant k * (2 * d))) * a (x - t • v) v ≤ f t x v ∧
      f t x v ≤ 2 * d * envelope k t x v := by
  refine ⟨?_,hf.1.le t x v⟩
  conv_rhs => rw [hf.eq ht x v hT]
  exact (mul_le_mul_of_nonneg_right
    (attenuation_lower_on t k hf.1.1 (hf.1.bound_on t) hf.1.radius_nonneg le_rfl le_rfl x v hT)
    (ha.bound _ _).1).trans (le_add_of_nonneg_right (hf.1.integratedGain_nonneg t x v))

/-- The analytic datum produces an explicit representative by pointwise iteration. -/
def focused (k : Kernel) (d : ℝ) : Gas := solutionFor k (datum k d)

/-- The pointwise limit solves the damped equation for the prescribed datum. -/
theorem focused_fixedPoint (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    IsMildFixedPoint k d (focused k d) :=
  (admissible_datum k hd).solution hd hs

/-- Quantitative convergence to any fixed point on the positive ball. -/
theorem IsMildFixedPoint.picard_gap (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (n : ℕ) :
    GasGap k (2 * d * (1 / 2) ^ n) (picard (mildMap k d) n) f :=
  IsPositiveSolution.picard_gap hf (admissible_datum k hd) hd hs n

end BoltzmannSoft.Plane
