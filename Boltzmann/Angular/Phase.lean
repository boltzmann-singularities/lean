module

public import Boltzmann.Angular.Increment
public import Boltzmann.Estimates
public import Boltzmann.Data.Moments

/-!
# Local bounds from the phase estimates

This is the reduction from `eq:approx` (1.3) to the input of the Taylor estimate
in `eq:slow`. `Angular.time_localBound` retains the power (i−p)₊ of the
jump radius even when the derivative order i exceeds p. At time order zero,
`Angular.phase_uniform` treats the solution and its error together.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular

open MeasureTheory Set
open scoped ContDiff

/-- Fixed-time function on the product phase space. -/
def slice (f : Gas) (t : ℝ) (z : Vel × Vel) : ℝ := f t z.1 z.2

/-- Common positive constant for the four required phase orders. -/
def phaseConstant (C : ℕ → ℝ) : ℝ := 1 + |C 0| + |C 1| + |C 2| + |C 3|

/-- Positivity of the common constant. -/
theorem phaseConstant_pos (C : ℕ → ℝ) : 0 < phaseConstant C := by
  unfold phaseConstant
  positivity

/-- Upper bound on each phase constant up to the third. -/
theorem le_phaseConstant (C : ℕ → ℝ) {j : ℕ} (hj : j ≤ 3) : C j ≤ phaseConstant C := by
  unfold phaseConstant
  interval_cases j <;> linarith [abs_nonneg (C 0), abs_nonneg (C 1), abs_nonneg (C 2),
    abs_nonneg (C 3), le_abs_self (C 0), le_abs_self (C 1), le_abs_self (C 2), le_abs_self (C 3)]

variable {p γ s t ε r : ℝ} {N : Bool} {K i j : ℕ} {f g : Gas} {C : ℕ → ℝ}

/-- Agreement of the two conventions at an interior time, as functions of
the entire phase point, so phase derivatives can be taken afterwards. -/
theorem time_slice_eq (hf : PhaseRegular K f) (hi : i ≤ K) (ht : t ∈ Ioo (0 : ℝ) 2) :
    slice (timeD i f) t = slice (slabD i f) t :=
  funext fun z => (hf.slabD_eq hi ht z.1 z.2).symm

/-- The time derivatives are smooth in phase space at interior times. -/
theorem smooth_time_slice (hf : PhaseRegular K f) (hi : i ≤ K) (ht : t ∈ Ioo (0 : ℝ) 2) :
    ContDiff ℝ ∞ (slice (timeD i f) t) := by
  rw [time_slice_eq hf hi ht]
  exact hf.phase i hi _ (Ioo_subset_Icc_self ht)

/-- Uniform unweighted version of the first four phase bounds in `eq:approx`
at time order zero. -/
theorem phase_uniform (hp : 0 ≤ p) (ha : Approximation p ε K C f g) (hε : 0 < ε)
    (ht : t ∈ Icc (0 : ℝ) 2) (hj : j ≤ 3) (z : Vel × Vel) :
    ‖iteratedFDeriv ℝ j (slice f t) z‖ ≤ phaseConstant C * ε ∧
    ‖iteratedFDeriv ℝ j (slice (f - g) t) z‖ ≤ phaseConstant C * ε ^ 2 := by
  have h := ha.bounds hε (Nat.zero_le K) j ht z.1 z.2
  simp only [slabD_zero, pow_zero, mul_one] at h
  have hc := le_phaseConstant C hj
  have hw := W_le_one hp t z.1 z.2
  have hpos := (W_pos p t z.1 z.2).le
  have hC := (phaseConstant_pos C).le
  exact ⟨h.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc hε.le) hw hpos
      (mul_nonneg hC hε.le)).trans_eq (mul_one _)),
    h.2.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg ε)) hw hpos
      (mul_nonneg hC (sq_nonneg _))).trans_eq (mul_one _))⟩

/-- Uniform growth factor for velocities reached by jumps up to size r. -/
theorem velocity_factor (hp : 0 ≤ p) (hi : i ≤ K) {v w : Vel} (hw : ‖w - v‖ ≤ r)
    (t : ℝ) (x : Vel) :
    bracket w ^ i * W p t x w ≤ (2 + ‖v‖) ^ K *
      Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0) := by
  have hV := bracket_pos w
  have h₁ : bracket w ≤ 1 + ‖w‖ := by
    nlinarith [bracket_sq w, norm_nonneg w]
  have h₂ := norm_sub_norm_le w v
  have hs := (slow_sqrt_lower r).1
  have ht := (slow_sqrt_lower r).2
  have h₃ : bracket w ≤ (2 + ‖v‖) * Real.sqrt (1 + r ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg v)]
  have hk : max ((i : ℝ) - p) 0 ≤ (K : ℝ) :=
    max_le (by linarith [show (i : ℝ) ≤ K by exact_mod_cast hi]) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (W_le_tail hp t x w)
    (pow_nonneg hV.le _)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hV, ← sub_eq_add_neg]
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_bracket w)
    (le_max_left ((i : ℝ) - p) 0)).trans ?_
  refine (Real.rpow_le_rpow hV.le h₃ (le_max_right _ 0)).trans ?_
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), ← Real.rpow_natCast (2 + ‖v‖) K]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v] : (1 : ℝ) ≤ 2 + ‖v‖) hk) (by positivity)

/-- Local bound in the exact form needed for the angular integral. -/
theorem time_localBound (hp : 0 ≤ p) (hf : PhaseRegular K f) (ha : Approximation p ε K C f g)
    (hε : 0 < ε) (hi : i ≤ K) (ht : t ∈ Ioo (0 : ℝ) 2) (z : Vel × Vel) (r : ℝ) :
    LocalBound (slice (timeD i f) t) z r (phaseConstant C * ε * ((2 + ‖z.2‖) ^ K *
      Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0))) := by
  have hF := smooth_time_slice hf hi ht
  rw [time_slice_eq hf hi ht] at hF ⊢
  have hbound (j : ℕ) (hj : j ≤ 3) (y : Vel × Vel) (hy : ‖y - z‖ ≤ r) :
      ‖iteratedFDeriv ℝ j (slice (slabD i f) t) y‖ ≤ phaseConstant C * ε * ((2 + ‖z.2‖) ^ K *
        Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0)) := by
    have h := (ha.bounds hε hi j (Ioo_subset_Icc_self ht) y.1 y.2).1
    have hyv : ‖y.2 - z.2‖ ≤ r := (le_max_right _ _).trans (by rwa [Prod.norm_def] at hy)
    have hc := (phaseConstant_pos C).le
    have hv := (bracket_pos y.2).le
    have hw := (W_pos p t y.1 y.2).le
    rw [mul_assoc (C j * ε)] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_phaseConstant C hj) hε.le)
      (velocity_factor hp hi hyv t y.1) (by positivity) (by positivity))
  refine ⟨hF.of_le (by simp), fun y hy => ?_, hbound 2 (by decide)⟩
  simpa only [norm_iteratedFDeriv_zero] using hbound 0 (by decide) y hy

end Boltzmann.Angular
