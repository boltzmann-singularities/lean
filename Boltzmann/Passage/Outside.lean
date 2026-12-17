module

public import Boltzmann.Angular.Gradient
public import Boltzmann.Data.Spacetime

/-!
# Extra partner decay off the focusing slice

For §5 the bound on a free line controls the product of the partner
density with the square of the relative speed. The constant depends
only on a lower bound on the distance to the focus and on the line.
This permits the direct use of a second-order Taylor estimate for all
jump sizes, even when the angular mass is infinite.

Section 5 (`sec:limit`). See `Passage.Slice.outside` and `Passage.slice_of_approximation`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Passage
open MeasureTheory Set Angular

/-- Cost of the extra factor 1 + r² on a characteristic. -/
def lineFactor (δ : ℝ) (y v : Vel) : ℝ := 1 + ((1 + ‖y + v‖) / δ) ^ 2

/-- The cost of the velocity correction is strictly positive. -/
theorem lineFactor_pos (δ : ℝ) (y v : Vel) : 0 < lineFactor δ y v := by
  unfold lineFactor
  positivity

variable {δ t p A M ε : ℝ} {f g : Gas} {C : ℕ → ℝ}

private theorem relative_control (hδ : 0 < δ) (ht : δ ≤ |1 - t|) (y v z : Vel) :
    1 + ‖z - v‖ ^ 2 ≤ lineFactor δ y v * H t (y + t • v) z ^ 2 := by
  let x := y + t • v
  have hy : Y t x z - (y + v) = (1 - t) • (z - v) := by unfold Y x; module
  have h1 : 1 ≤ H t x z := one_le_bracket _
  have h2 : δ * ‖z - v‖ ≤ (1 + ‖y + v‖) * H t x z := by
    calc
      _ ≤ |1 - t| * ‖z - v‖ := by gcongr
      _ = ‖Y t x z - (y + v)‖ := by rw [hy, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖Y t x z‖ + ‖y + v‖ := norm_sub_le _ _
      _ ≤ H t x z + ‖y + v‖ * H t x z := add_le_add (norm_le_bracket _)
        (le_mul_of_one_le_right (norm_nonneg _) h1)
      _ = _ := by ring
  have h3 : ‖z - v‖ ≤ (1 + ‖y + v‖) / δ * H t x z := by
    rwa [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow] at h4
  unfold lineFactor
  rw [add_mul, one_mul]
  exact add_le_add (one_le_pow₀ h1) h4

/-- The first factor W absorbs the quadratic angular cost at large speed. -/
theorem outside_weight (hp : 0 ≤ p) (hδ : 0 < δ) (ht : δ ≤ |1 - t|) (y v z : Vel) :
    W p t (y + t • v) z * (1 + ‖z-v‖ ^ 2) ≤ lineFactor δ y v * bracket z ^ (-p) := by
  let x := y + t • v
  have h1 : 1 ≤ H t x z := one_le_bracket _
  have hH : 0 < H t x z := bracket_pos _
  have hle : H t x z ^ (-m p) * H t x z ^ 2 ≤ 1 := by
    rw [← Real.rpow_ofNat (H t x z) 2, ← Real.rpow_add hH]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by unfold m; linarith)
  have h := mul_le_mul_of_nonneg_left (relative_control hδ ht y v z) (W_pos p t x z).le
  refine h.trans ?_
  change _ ≤ lineFactor δ y v * bracket z ^ (-p)
  calc
    _ = lineFactor δ y v * bracket z ^ (-p) * (H t x z ^ (-m p) * H t x z ^ 2) := by
      change W p t x z * (lineFactor δ y v * H t x z ^ 2) = _
      unfold W
      ring
    _ ≤ _ := mul_le_of_le_one_right
      (mul_nonneg (lineFactor_pos _ _ _).le (Real.rpow_nonneg (bracket_pos _).le _)) hle

/-- Conditions on a velocity slice sufficient for passage to the limit
at a given incoming velocity. -/
structure Outside (p A M : ℝ) (v : Vel) (g : Vel → ℝ) : Prop where
  /-- Measurability, also for the varying azimuthal law. -/
  measurable : Measurable g
  /-- Extra tail bound from the transported spatial weight. -/
  tail : ∀ z, |g z| * (1 + ‖z - v‖ ^ 2) ≤ A * bracket z ^ (-p)
  /-- Uniform bound for the inner average. -/
  bound : ∀ w, |g w| ≤ M
  /-- Pointwise cancellation after the circle integration. -/
  average : ∀ e : Vel, ∀ b : ℝ,
    |(∫ ω, g (v + b • ω) ∂azimuth e) - g v| ≤ M * b ^ 2

/-- Time slices retaining just the bounds needed for convergence. -/
structure Slice (p A M t : ℝ) (f : Gas) : Prop where
  /-- The weighted estimate at order zero. -/
  weight : ∀ x v, |f t x v| ≤ A * W p t x v
  /-- The next phase derivatives are bounded uniformly. -/
  derivatives : Angular.PhaseBounds (Angular.slice f t) M

/-- Uniform ordinary-time control from the phase derivative estimates. -/
theorem Slice.outside (h : Slice p A M t f) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hδ : 0 < δ) (ht : δ ≤ |1 - t|) (y v : Vel) :
    Outside p (A * lineFactor δ y v) M v (f t (y + t • v)) := by
  let x := y + t • v
  have hb := h.derivatives
  have hc : Continuous (f t x) :=
    hb.smooth.continuous.comp (show Continuous (fun w : Vel => (x,w)) by fun_prop)
  have hu (z : Vel × Vel) : ‖Angular.slice f t z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using hb.bound 0 (by decide) z
  refine ⟨hc.measurable, ?_, fun w => hu (x,w), ?_⟩
  · intro z
    have ht' := mul_le_mul_of_nonneg_left (outside_weight hp hδ ht y v z) hA
    rw [← mul_assoc, ← mul_assoc] at ht'
    exact (mul_le_mul_of_nonneg_right (h.weight x z) (by positivity)).trans ht'
  intro e b
  have hM := (norm_nonneg _).trans (hu (x,v))
  have he := Angular.average_sub_le (hb.smooth.of_le (by norm_num))
    (z := (x,v)) (a := b) hM (fun z _ => hb.bound 2 (by decide) z) e
  simpa only [Angular.average, Angular.slice, Angular.jump_apply, Prod.mk_add_mk, add_zero,
    Real.norm_eq_abs, x] using he

/-- The `eq:approx` bound at time order zero provides a common choice of
the two constants controlling slices. -/
theorem slice_of_approximation {k : ℕ} (hp : 0 ≤ p) (hε : 0 < ε)
    (hf : PhaseRegular k f) (ha : Approximation p ε k C f g)
    (ht : t ∈ Icc (0 : ℝ) 2) :
    Slice p (C 0 * ε) (phaseConstant C * ε) t f := by
  refine ⟨?_, phaseBounds_of_approximation hp hf ha hε ht⟩
  intro x v
  simpa only [slabD_zero, norm_phaseD_zero, pow_zero, mul_one] using
    (ha.bounds hε (Nat.zero_le k) 0 ht x v).1

end Boltzmann.Passage
