module

public import BoltzmannBlowup.Fluid.Perturb.Initial
public import BoltzmannBlowup.Fluid.Mild.Volterra

/-!
# A Gronwall estimate with an initial threshold

For `eq:control` we apply the characteristic estimate to the difference of
two displaced solutions. The linear source bound is needed only for
comparison constants larger than the initial bound. This permits a
different comparison argument at each velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U D K : ℝ} {F S W : Gas}

/-- An integral equation with a comparison threshold D. -/
structure Comparison (ε T U D K : ℝ) (W F S : Gas) : Prop where
  /-- The time-integrated source along each characteristic. -/
  integrable : ∀ y v, IntegrableOn (fun s => S s (freeX ε s y v) v) (Icc 0 U)
  /-- Free transport followed by integration. -/
  mild : ∀ t ∈ Icc 0 U, ∀ y v,
    F t (freeX ε t y v) v = F 0 y v + ∫ s in Icc 0 t, S s (freeX ε s y v) v
  /-- Initial bound. -/
  initial : ∀ x v, |F 0 x v| ≤ D * W 0 x v
  /-- Linear estimate for all comparison constants at least D. -/
  source : ∀ t ∈ regularTimes T U, ∀ x, ∀ a ≥ D,
    (∀ z, |F t x z| ≤ a * W t x z) → ∀ v, |S t x v| ≤ K * a * timeWeight T t * W t x v

private theorem improve (hT : 0 ≤ T) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hw : FlightWeight ε U 1 W) (h : Comparison ε T U D K W F S)
    {A : ℝ} (hA : D ≤ A)
    (hb : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ A * clock T (2*K) t * W t x v) :
    ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ (D+A/2) * clock T (2*K) t * W t x v := by
  intro t ht x v
  have ha := hD.trans hA
  have hr : 0 ≤ 2*K := by positivity
  have hs : ∀ s ∈ regularTimes T U, ∀ y z,
      |S s y z| ≤ K * (A * clock T (2*(K*1)) s) * timeWeight T s * W s y z := by
    intro s hs y
    rw [mul_one]
    exact h.source s hs y _ (hA.trans (le_mul_of_one_le_right ha (clock_one hr _ _))) (hb s hs.1 y)
  have hh := response_bound hT hK ha hw h.integrable hs t ht x v
  rw [mul_one] at hh
  have hw' := hw.compare t ht 0 ⟨le_rfl,ht.1⟩ x v
  rw [zero_sub, one_mul] at hw'
  have hi := (h.initial (freeX ε (-t) x v) v).trans (mul_le_mul_of_nonneg_left hw' hD)
  have heq : F t x v = F 0 (freeX ε (-t) x v) v + transportIntegral ε S t x v := by
    simpa only [freeX_add, add_neg_cancel, freeX_zero, transportIntegral, sub_eq_add_neg]
      using h.mild t ht (freeX ε (-t) x v) v
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add hi hh).trans ?_)
  rw [add_mul, add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hD (clock_one hr _ _)) (hw.nonneg t ht x v)) _

/-- Remove any finite preliminary bound, uniformly up to the focusing time. -/
theorem Comparison.bound (h : Comparison ε T U D K W F S)
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hK : 0 ≤ K) (hw : FlightWeight ε U 1 W)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ Control U W F C) :
    Control U W F (2 * D * clock T (2*K) U) := by
  obtain ⟨C,hC,hb⟩ := hf
  have hr : 0 ≤ 2*K := by positivity
  have hi (n : ℕ) : ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v| ≤ (2 * D + C * (1/2) ^ n) * clock T (2*K) t * W t x v := by
    induction n with
    | zero =>
      intro t ht x v
      rw [pow_zero,mul_one]
      exact (hb t ht x v).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity : 0 ≤ 2*D)).trans
          (le_mul_of_one_le_right (by positivity) (clock_one hr _ _))) (hw.nonneg t ht x v))
    | succ n ih =>
      have hh := improve hT hD hK hw h
        (A := 2*D+C*(1/2)^n) (by linarith [show 0 ≤ C * (1/2)^n by positivity]) ih
      rwa [show 2*D+C*(1/2)^(n+1) = D+(2*D+C*(1/2)^n)/2 by rw [pow_succ]; ring]
  intro t ht x v
  have hn : Tendsto (fun n : ℕ => (2*D+C*(1/2)^n) * clock T (2*K) t * W t x v) atTop
      (𝓝 (2*D*clock T (2*K) t * W t x v)) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simpa using ((((h₀.const_mul C).const_add (2*D)).mul_const (clock T (2*K) t)).mul_const (W t x v))
  exact (ge_of_tendsto hn (.of_forall (fun n => hi n t ht x v))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (clock_mono hr T ht.2) (by positivity)) (hw.nonneg t ht x v))

end BoltzmannBlowup.Fluid.Perturb
