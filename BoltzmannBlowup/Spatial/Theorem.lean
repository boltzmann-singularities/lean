module

public import BoltzmannBlowup.Parameters
public import BoltzmannBlowup.Spatial.Limit

/-!
# Spatial derivative breakdown for every hard potential

The spatial part of `theo:main` follows from the uniform derivative
expansion after `eq:profile` and the classical upper bound on
`eq:difference`. We use the trace of the solution on the first spatial
axis at velocity zero. The mesh is chosen separately for each kernel.
The two analytic estimates are hypotheses of `spatial_derivative_unbounded`.

§2.8, `eq:difference` (2.10).
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup

/-- The value at position r e₁ and velocity zero, with time held fixed. -/
def firstAxisTrace (f : Gas) (t r : ℝ) : ℝ :=
  f t (EuclideanSpace.single (0 : Fin 3) r) 0

/-- The forward difference of the order prescribed by the kernel. -/
def spatialDifference (k : Kernel) : (ℕ → ℝ) → ℝ :=
  if differenceOrder k = 3 then thirdDiff
  else if differenceOrder k = 4 then fourthDiff else fifthDiff

/-- The selected stencil always uses precisely the prescribed order. -/
theorem spatial_difference_cases (k : Kernel) :
    (differenceOrder k = 3 ∧ spatialDifference k = thirdDiff) ∨
    (differenceOrder k = 4 ∧ spatialDifference k = fourthDiff) ∨
    (differenceOrder k = 5 ∧ spatialDifference k = fifthDiff) := by
  rcases difference_order_cases k with hm | hm | hm <;> simp [spatialDifference, hm]

/-- Derivative expansion along the parallel lines at v = 0 for each
admissible mesh. The coefficients are c₀^(1−q) and c₁^(1−q) from
`eq:profile`. The common attenuation integral belongs to the prefactor
inside `ParallelExpansion`. -/
def SpatialExpansion (k : Kernel) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / spatialIndex k →
    ParallelExpansion u (differenceOrder k) b
      ((1 / (1 + widthExponent k)) ^ (1 - 9 / 10 : ℝ))
      ((b / widthExponent k) ^ (1 - 9 / 10 : ℝ))

/-- Classical mean value bound on [0,mh], with h^m written as τ^(bm).
For smooth traces the supremum of the absolute derivative on this
compact segment is attained. -/
def SpatialDerivativeBound (k : Kernel) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / spatialIndex k →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∃ r ∈ Icc (0 : ℝ) ((differenceOrder k : ℝ) * τ ^ b),
        |spatialDifference k (fun j => lineSamples u b τ j t)| ≤
          τ ^ (b * (differenceOrder k : ℝ)) * |iteratedDeriv (differenceOrder k) (u t) r|

/-- Every neighbourhood of the focus contains a point before time one
at which the m-th derivative of the scalar trace exceeds any prescribed
threshold in absolute value. -/
theorem trace_derivative_unbounded (k : Kernel) (u : ℝ → ℝ → ℝ)
    (hexp : SpatialExpansion k u) (hupper : SpatialDerivativeBound k u) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (u t) r| := by
  intro δ hδ M
  obtain ⟨b, hb, _, hu, hp⟩ := exists_derivative_mesh k
  have hgap := (profile_cutoff_gap k hb hu).2.2
  have hl := large_spatial_differences (spatial_difference_cases k) hgap hp (hexp b hb hu) M
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < min 1 δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one hδ))
  have hpow : Tendsto (fun τ : ℝ => τ ^ b) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun τ : ℝ => τ ^ b) := Real.continuous_rpow_const hb.le
    simpa only [Real.zero_rpow hb.ne'] using
      (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  have hspace : Tendsto (fun τ : ℝ => (differenceOrder k : ℝ) * τ ^ b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (differenceOrder k : ℝ)
  have h : ∀ᶠ _τ in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (u t) r| := by
    filter_upwards [hl, hupper b hb hu, hsmall, hspace.eventually (gt_mem_nhds hδ),
      eventually_mem_nhdsWithin] with τ hτ hbound hs hx ht
    change 0 < τ at ht
    obtain ⟨h1, hδ'⟩ := lt_min_iff.mp hs
    obtain ⟨t, htime, hc⟩ := hτ
    obtain ⟨r, hr, hd⟩ := hbound t htime
    refine ⟨t, ⟨by linarith only [htime.1, hδ'], by linarith only [htime.2, ht]⟩,
      by linarith only [htime.1, h1], r, ?_, ?_⟩
    · rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hx
    · exact lt_of_mul_lt_mul_left (hc.trans_le hd) (Real.rpow_nonneg ht.le _)
  exact h.exists.choose_spec

/-- Spatial conclusion of `theo:main` on the actual first-axis trace of
the phase density, for all relative speed exponents in [0,1]. -/
theorem spatial_derivative_unbounded (k : Kernel) (f : Gas)
    (hexp : SpatialExpansion k (firstAxisTrace f))
    (hupper : SpatialDerivativeBound k (firstAxisTrace f)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧
        M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| :=
  trace_derivative_unbounded k (firstAxisTrace f) hexp hupper

end BoltzmannBlowup
