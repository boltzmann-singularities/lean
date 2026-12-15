module

public import BoltzmannBlowup.Spatial.Theorem
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Tactic.Ring

/-!
# Mean value formula for the spatial differences in (2.10)

The order-n forward difference at x is h^n times an actual n-th derivative
on the stencil interval. This follows by applying the one-dimensional
mean value theorem to the order-(n−1) difference, commuting translations
with differentiation and repeating. In particular, the upper estimate
in `SpatialDerivativeBound` follows from pre-focus spatial smoothness.

§2.8, `eq:difference` (2.10). Main declarations `spatial_difference_eq_axisDelta`,
`spatial_bound_of_smooth` and `spatial_unbounded_of_smooth`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

/-- Repeated translation differences of a scalar function. -/
def axisDelta (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => fun x => axisDelta h f n (x + h) - axisDelta h f n x

/-- Translations and hence their iterated differences commute with the derivative. -/
theorem axisDelta_deriv (h : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (axisDelta h f n) (axisDelta h (deriv f) n x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasDerivAt
  | succ n ih =>
    exact (HasDerivAt.comp_add_const x h (ih (x + h))).sub (ih x)

/-- Exact forward difference formula for every order n and every positive step. -/
theorem axisDelta_mvt {h : ℝ} (hh : 0 < h) (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : ℝ) :
    ∃ r ∈ Icc x (x + n * h), axisDelta h f n x = h ^ n * iteratedDeriv n f r := by
  induction n generalizing x f with
  | zero => exact ⟨x, by simp, by simp [axisDelta]⟩
  | succ n ih =>
    obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hf
    have hdΔ := axisDelta_deriv h hd n
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (axisDelta h f n)
      (axisDelta h (deriv f) n) (lt_add_of_pos_right x hh)
      (fun s _ => (hdΔ s).continuousAt.continuousWithinAt) (fun s _ => hdΔ s)
    obtain ⟨r, hr, hr'⟩ := ih (x := y) (f := deriv f) hd'
    refine ⟨r, ⟨hy.1.le.trans hr.1, ?_⟩, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hy.2, hr.2]
    · rw [add_sub_cancel_left] at he
      change axisDelta h f n (x + h) - axisDelta h f n x = _
      rw [← (eq_div_iff hh.ne').mp he, hr', iteratedDeriv_succ', pow_succ]
      ring

/-- The stencils for m = 3, 4 and 5 agree with the recursive difference. -/
theorem spatial_difference_eq_axisDelta (k : Kernel) (h : ℝ) (f : ℝ → ℝ) :
    spatialDifference k (fun j => f (j * h)) = axisDelta h f (differenceOrder k) 0 := by
  rcases spatial_difference_cases k with ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩
  · rw [hm, hΔ]
    norm_num [thirdDiff, axisDelta]
    ring_nf
  · rw [hm, hΔ]
    norm_num [fourthDiff, axisDelta]
    ring_nf
  · rw [hm, hΔ]
    norm_num [fifthDiff, axisDelta]
    ring_nf

/-- The upper estimate after (2.10), with the derivative evaluated at
a point of the stencil segment. No quantitative smoothness bound is needed. -/
theorem spatial_bound_of_smooth (k : Kernel) {u : ℝ → ℝ → ℝ}
    (hu : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (u t)) : SpatialDerivativeBound k u := by
  intro b _ _
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall, eventually_mem_nhdsWithin] with τ hs hτ
  change 0 < τ at hτ
  intro t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hs, ht.1], by linarith only [hτ, ht.2]⟩
  have hp := Real.rpow_pos_of_pos hτ b
  obtain ⟨r, hr, he⟩ := axisDelta_mvt hp (differenceOrder k) (hu t ht') 0
  rw [zero_add] at hr
  refine ⟨r, hr, ?_⟩
  unfold lineSamples
  apply le_of_eq
  rw [spatial_difference_eq_axisDelta, he, abs_mul, abs_of_nonneg (pow_nonneg hp.le _),
    Real.rpow_mul_natCast hτ.le]

/-- Spatial blow-up from the expansion after (2.9) and smooth spatial
slices at zero velocity. This discharges the classical estimate required
by `spatial_derivative_unbounded`. -/
theorem spatial_unbounded_of_smooth (k : Kernel) (f : Gas)
    (hexp : SpatialExpansion k (firstAxisTrace f))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧
        M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| := by
  refine spatial_derivative_unbounded k f hexp (spatial_bound_of_smooth k ?_)
  intro t ht
  have he : (fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r) =
      (fun r : ℝ => r • (EuclideanSpace.single (0 : Fin 3) 1 : Vel)) := by
    ext r i
    simp only [EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split <;> simp
  have hl : ContDiff ℝ ∞ (fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r) := by
    rw [he]
    exact contDiff_id.smul_const (EuclideanSpace.single (0 : Fin 3) 1 : Vel)
  exact (hs t ht).comp hl

end BoltzmannBlowup
