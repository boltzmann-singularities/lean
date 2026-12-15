module

public import BoltzmannBlowup.Fluid.Mild.Faster

/-!
# Short-time weights and velocity moments

Section 5, `eq:gain`, `eq:control`. The stronger bound on a compact
pre-focusing slab follows by first placing W∗ on the faster input.
Both inputs in the difference equation can then be estimated with W∗,
giving a faster velocity tail for R and two velocity moments for L.
The main declarations are `short_pair` and `short_moment_control`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T S B C : ℝ}

/-- Exact transport of the short-time envelope. -/
theorem flight_short (ε T S : ℝ) : FlightWeight ε S 1 (shortEnvelope ε T) := by
  refine ⟨zero_lt_one,fun _ _ _ _ => (short_pos _ _ _ _ _).le,?_⟩
  intro t ht s hs x v
  rw [short_flight, one_mul]

/-- The weight W∗ is admissible on the faster input on every pre-focusing slab. -/
theorem short_faster (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) :
    ∃ K : ℝ, Faster ε T S K (shortEnvelope ε T) := by
  obtain ⟨K,hK,hk⟩ := gain_short hε hS hST
  refine ⟨K,hK,fun _ _ _ => (short_pos _ _ _ _ _).le,measurable_short _ _,?_⟩
  intro t ht x v
  refine (hk t ht.1 x v).enlarge ?_
  exact mul_le_mul (le_mul_of_one_le_right hK.le (timeWeight_one ht.2))
    (power_le_short _ _ _ _ _) (Real.rpow_nonneg (bracket_pos _).le _)
    (mul_nonneg hK.le (timeWeight_nonneg _ _))

/-- The larger exponent of the background suffices for W∗. -/
theorem rapid_le_short (ε T t : ℝ) (x v : Vel) :
    rapid t x v ≤ shortEnvelope ε T t x v := by
  refine (decay_mono (by norm_num : (11 : ℝ) / 2 ≤ 8) v).trans ?_
  simpa only [neg_div] using power_le_short ε T t x v

/-- Uniform propagation of W∗ for all solutions with small enough initial pulse. -/
theorem short_propagation (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ {bounded : Bool} {G H F : Gas},
      Pulse.Bounds ε T δ bounded H → Control S rapid G B → Solution ε T S B F →
      Initial ε T G H F → Control S (shortEnvelope ε T) F D := by
  have hT := hS.trans hST.le
  obtain ⟨K,h⟩ := short_faster hε hS hST
  obtain ⟨C,k⟩ := kernel_bounds hε hT (hST.le.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨D,hD,hd⟩ := h.propagate k hT hB (flight_short _ _ _)
  refine ⟨D * (B + Real.exp (T / ε ^ 2)),by positivity,?_⟩
  intro δ hδ hδ1 bounded G H F hh hg hf hi
  refine hd (by positivity) hf ?_
  intro x v
  have hn : narrow ε T decayP 0 x v ≤ shortEnvelope ε T 0 x v :=
    le_add_of_nonneg_right (Real.rpow_nonneg (bracket_pos _).le _)
  have hp := (hh.value 0 x v).trans
    ((mul_le_of_le_one_left (narrow_pos _ _ _ _ _ _).le hδ1).trans hn)
  rw [hi, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hg 0 ⟨le_rfl,hS⟩ x v).trans
    (mul_le_mul_of_nonneg_left (rapid_le_short _ _ _ _ _) hB)) ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hh.nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

/-- W∗ on both inputs gains the velocity tail of exponent eleven halves. -/
theorem short_pair (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (k : KernelBounds ε T S C) :
    ∃ K : ℝ, PairBounds T S K (shortEnvelope ε T) (shortEnvelope ε T)
      (fun _ _ v => bracket v ^ (-(11 : ℝ) / 2)) := by
  obtain ⟨A,hA,ha⟩ := short_gain hε hS hST
  have hC := k.pos
  refine ⟨A + C, by positivity,measurable_short _ _,measurable_short _ _,
    fun _ _ _ => Real.rpow_nonneg (bracket_pos _).le _,power_le_short _ _,?_,?_⟩
  · intro t ht x v
    refine (ha t ht.1 x v).enlarge ?_
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hC.le).trans
      (le_mul_of_one_le_right (by positivity) (timeWeight_one ht.2)))
      (Real.rpow_nonneg (bracket_pos _).le _)
  · intro t ht x v
    have hm := (k.density t ht x).mono (g := shortEnvelope ε T t x)
      (fun z => (abs_of_pos (short_pos _ _ _ _ _)).le.trans (short_le_envelope _ _ _ _ _))
    have hv : 0 ≤ rapid t x v := Real.rpow_nonneg (bracket_pos _).le _
    have hk := timeWeight_nonneg T t
    refine (hm.const_mul hv).enlarge ?_
    rw [mul_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hk)
      (by simpa only [rapid,neg_div] using decay_mono (by norm_num : (11 : ℝ) / 2 ≤ 8) v)
      hv (by positivity)

/-- Weighted estimates in W∗ control the second absolute velocity moment. -/
theorem short_moment_control {D : ℝ} {F : Gas} (hD : 0 ≤ D)
    (hf : Control S (shortEnvelope ε T) F D)
    (hm : ∀ t ∈ Icc 0 S, ∀ x, IntegralBound volume
      (fun v => bracket v ^ 2 * shortEnvelope ε T t x v) C)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x : Vel) :
    IntegralBound volume (fun v => bracket v ^ 2 * F t x v) (D * C) := by
  refine (hm t ht x).dom hD ?_
  intro v
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hf t ht x v) (sq_nonneg _)

end BoltzmannBlowup.Fluid.Mild
