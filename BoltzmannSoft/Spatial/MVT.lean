module

public import BoltzmannSoft.Spatial.LogDifference
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Tactic.Ring

/-!
# Mean value formula and spatial unboundedness

In §2.6, `eq:diff` (2.11), a difference of order n equals h^n times
an actual n-th derivative on the stencil. The mean value theorem gives
`axisDelta_mvt`. Applying this to the larger endpoint in (2.11) at
velocity zero yields `spatial_unbounded_of_smooth` for Theorem 1.

Main declarations `iteratedDeriv_firstAxisTrace` and `spatial_breakdown_of_smooth`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoltzmannSoft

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

/-- The two stencils in (2.11) agree with the recursive difference. -/
theorem spatial_difference_eq_axisDelta (k : Kernel) (h : ℝ) (f : ℝ → ℝ) :
    spatialDifference k (fun j => f (j * h)) = axisDelta h f (differenceOrder k) 0 := by
  rcases spatial_difference_cases k with ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩
  · rw [hm, hΔ]
    norm_num [secondDiff, axisDelta]
    ring_nf
  · rw [hm, hΔ]
    norm_num [thirdDiff, axisDelta]
    ring_nf

/-- The logarithmic lower bound at zero velocity forces blowup of the
first-axis derivative, at points strictly before time one. -/
theorem spatial_unbounded_of_trace {k : Kernel} {f : Gas}
    (hd : LogDifference k f)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (firstAxisTrace f t)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| := by
  intro δ hδ M
  obtain ⟨b, hb, _, hu, hp⟩ := exists_derivative_mesh k
  obtain ⟨C, hC, h⟩ := hd b hb hu
  have hpow : Tendsto (fun τ : ℝ => τ ^ b) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun τ : ℝ => τ ^ b) := Real.continuous_rpow_const hb.le
    simpa only [Real.zero_rpow hb.ne'] using
      (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  have hspace := hpow.const_mul (differenceOrder k : ℝ)
  rw [mul_zero] at hspace
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < min 1 δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one hδ))
  obtain ⟨τ, hτ, hτ', hspace', hlarge, hbound⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and ((hspace.eventually (gt_mem_nhds hδ)).and
      (((profileScale_atTop hC).eventually (eventually_gt_atTop M)).and h)))).exists
  change 0 < τ at hτ
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hτ'
  have ht : 1 - τ ≤ 1 - τ / 2 := by linarith only [hτ]
  let N := fun t => |spatialDifference k (fun j => firstAxisTrace f t (j * τ ^ b))|
  have hmax : τ * profileScale C τ ≤ max (N (1 - τ)) (N (1 - τ / 2)) := by
    simpa only [N, firstAxisTrace, parallelPoint, smul_zero, add_zero] using hbound 0 (by simp)
  obtain ⟨t, ht', hN⟩ : ∃ t ∈ Icc (1 - τ) (1 - τ / 2), τ * profileScale C τ ≤ N t := by
    rcases le_max_iff.mp hmax with ha | hb'
    · exact ⟨_, ⟨le_rfl, ht⟩, ha⟩
    · exact ⟨_, ⟨ht, le_rfl⟩, hb'⟩
  have ht₀ : 0 < t := by linarith only [h₁, ht'.1]
  have ht₁ : t < 1 := by linarith only [hτ, ht'.2]
  obtain ⟨r, hr, he⟩ :=
    axisDelta_mvt (Real.rpow_pos_of_pos hτ b) (differenceOrder k) (hs t ⟨ht₀, ht₁⟩) 0
  rw [zero_add] at hr
  refine ⟨t, ⟨by linarith only [ht'.1, h₂], ht₁⟩, ht₀, r, ?_, ?_⟩
  · rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hspace'
  · unfold N at hN
    rw [spatial_difference_eq_axisDelta, he, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hτ.le b) _), ← Real.rpow_mul_natCast hτ.le] at hN
    have hstep := Real.rpow_le_rpow_of_exponent_ge hτ h₁.le hp.le
    rw [Real.rpow_one] at hstep
    exact hlarge.trans_le (le_of_mul_le_mul_left
      (hN.trans (mul_le_mul_of_nonneg_right hstep (abs_nonneg _))) hτ)

/-- The first coordinate axis as a continuous linear map. -/
def firstAxis : ℝ →L[ℝ] Vel :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) 1)

/-- The axis parameter is the first spatial coordinate. -/
theorem firstAxis_apply (r : ℝ) : firstAxis r = EuclideanSpace.single (0 : Fin 3) r := by
  ext i
  simp only [firstAxis, ContinuousLinearMap.toSpanSingleton_apply,
    EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split <;> simp

/-- The restriction to the first coordinate axis is the trace in the stencil. -/
theorem firstAxisTrace_eq (f : Gas) (t : ℝ) :
    firstAxisTrace f t = (fun x => f t x 0) ∘ firstAxis := by
  funext r
  rw [firstAxisTrace, Function.comp_apply, firstAxis_apply]

/-- The ordinary derivative on the trace agrees with the partial derivative
of the original spatial slice at the corresponding point. -/
theorem iteratedDeriv_firstAxisTrace {f : Gas} {t : ℝ}
    (hs : ContDiff ℝ ∞ (fun x => f t x 0)) (n : ℕ) (r : ℝ) :
    iteratedDeriv n (firstAxisTrace f t) r =
      iteratedFDeriv ℝ n (fun x => f t x 0) (firstAxis r)
        (fun _ => EuclideanSpace.single (0 : Fin 3) 1) := by
  rw [firstAxisTrace_eq, iteratedDeriv_eq_iteratedFDeriv,
    firstAxis.iteratedFDeriv_comp_right hs r (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [firstAxis_apply]

/-- Spatial unboundedness from (2.11) and smooth spatial slices at zero velocity. -/
theorem spatial_unbounded_of_smooth (k : Kernel) (f : Gas)
    (hd : LogDifference k f)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧
        M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| := by
  refine spatial_unbounded_of_trace hd ?_
  intro t ht
  rw [firstAxisTrace_eq]
  exact (hs t ht).comp firstAxis.contDiff

/-- The first spatial partial derivative of order m is unbounded in
every neighbourhood of (1,0) on the zero velocity slice. -/
def SpatialBreakdown (k : Kernel) (f : Gas) : Prop :=
  ∀ U ∈ 𝓝 ((1 : ℝ), (0 : Vel)), ∀ M : ℝ,
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : Vel, (t, x) ∈ U ∧
      M < |iteratedFDeriv ℝ (differenceOrder k) (fun y => f t y 0) x
        (fun _ => EuclideanSpace.single (0 : Fin 3) 1)|

/-- The neighbourhood formulation of the spatial singularity in Theorem 1. -/
theorem spatial_breakdown_of_smooth {k : Kernel} {f : Gas} (hd : LogDifference k f)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    SpatialBreakdown k f := by
  intro U hU M
  obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨t, ht, ht₀, r, hr, hlarge⟩ := spatial_unbounded_of_smooth k f hd hs δ hδ M
  refine ⟨t, ⟨ht₀, ht.2⟩, firstAxis r, hmem ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right,
      firstAxis_apply, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    exact ⟨abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2, hδ]⟩, hr⟩
  · rw [← iteratedDeriv_firstAxisTrace (hs t ⟨ht₀, ht.2⟩)]
    exact hlarge

end BoltzmannSoft
