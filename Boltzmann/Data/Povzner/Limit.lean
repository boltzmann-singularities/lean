module

public import Boltzmann.Data.Povzner.Initial

/-!
# Arbitrary moments of the limiting solution

The regularised bounds for `eq:mom` (5.1) use the common amplitude and the
unregularised angular second moment. Fatou’s lemma carries the result to each
pointwise subsequential limit on the closed slab.

Theorems `Family.spatial_moment` and `Family.velocity_moment` compare each real
power to a larger even power of the same bracket.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter Set Topology

/-- All natural moments in a chosen phase weight, uniformly on the slab. -/
def AllMoments (f U : Gas) : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 2,
    IntegralBound (fun z : Vel × Vel => U t z.1 z.2 ^ b * f t z.1 z.2) C volume

/-- Hypotheses on a convergent sequence of regularisations. Neither the
index parametrisation nor any higher moments are prescribed. -/
structure Family (p γ A ε : ℝ) (μ : Measure ℝ) (F : ℕ → Gas) (f : Gas) : Prop where
  /-- Upper bound on ε used only in the exponential Gronwall factor. -/
  small : ε ≤ 1
  /-- Positive amplitude. -/
  positive : 0 < ε
  /-- Nonnegative uniform constant. -/
  nonneg : 0 ≤ A
  /-- Quadratic moment of the angular law. -/
  angular : Integrable (fun ρ : ℝ => ρ ^ 2) μ
  /-- Each approximant solves the regularised equation with a common envelope. -/
  approx : ∀ i, ∃ (j : ℝ) (ν : Measure ℝ) (Q : Gas),
    IsFiniteMeasure ν ∧ ν ≤ μ ∧ Regularised p γ j (A * ε) ν (F i) Q
  /-- Pointwise convergence on every time slice. -/
  pointwise : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun i => F i t x v) atTop (𝓝 (f t x v))

namespace Family

variable {p γ A ε : ℝ} {μ : Measure ℝ} {F : ℕ → Gas} {f : Gas}
  (h : Family p γ A ε μ F f)

include h

/-- Nonnegativity on the full slab passes to the limit. -/
theorem gas_nonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) : 0 ≤ f t x v := by
  apply ge_of_tendsto (h.pointwise t ht x v)
  apply Eventually.of_forall
  intro i
  obtain ⟨j, ν, Q, _, _, hi⟩ := h.approx i
  exact (hi.slice t ht).nonneg x v

/-- Uniform moment bound at every integer even order 2n+4. -/
theorem even_moment (d : Mode) (n : ℕ) {B : ℝ}
    (h₀ : ∀ i, IntegralBound (momentDensity (F i) d n 0) (B * ε) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (momentDensity f d n t) (propagated p γ A B μ d n * ε) volume := by
  refine bound_of_tendsto (F := fun i => momentDensity (F i) d n t) ?_ ?_
    (fun z => tendsto_const_nhds.mul (h.pointwise t ht z.1 z.2))
  · intro i
    obtain ⟨j, ν, Q, hν, hdom, hi⟩ := h.approx i
    exact Regularised.uniform_scaled d n h.small h.nonneg hi h.angular hdom (h₀ i) ht
  · intro i z
    obtain ⟨j, ν, Q, _, _, hi⟩ := h.approx i
    exact hi.density_nonneg d n ht z

/-- Increase an arbitrary order b to an even order and use that the bracket
is at least one. -/
theorem moment (d : Mode) (b : ℝ) {B : ℝ}
    (h₀ : ∀ i, IntegralBound (momentDensity (F i) d ⌈b⌉₊ 0) (B * ε) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (fun z : Vel × Vel => d.weight t z.1 z.2 ^ b * f t z.1 z.2)
      (propagated p γ A B μ d ⌈b⌉₊ * ε) volume := by
  let n := ⌈b⌉₊
  have hm : AEStronglyMeasurable (fun z : Vel × Vel => f t z.1 z.2)
      (volume : Measure (Vel × Vel)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun i => Function.uncurry (F i t))
      (fun i => ?_) (Eventually.of_forall fun z => h.pointwise t ht z.1 z.2)
    obtain ⟨j, ν, Q, _, _, hi⟩ := h.approx i
    exact (hi.slice t ht).measurable.aestronglyMeasurable
  have hle (z : Vel × Vel) :
      d.weight t z.1 z.2 ^ b * f t z.1 z.2 ≤ momentDensity f d n t z := by
    apply mul_le_mul_of_nonneg_right _ (h.gas_nonneg t ht _ _)
    rw [Mode.test_eq, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (d.one_le_weight _ _ _)
    push_cast
    exact (Nat.le_ceil b).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbound := h.even_moment d n h₀ ht
  have hi : Integrable (fun z : Vel × Vel => d.weight t z.1 z.2 ^ b * f t z.1 z.2) := by
    apply hbound.integrable.mono' (((d.measurable_weight t).pow_const b).aestronglyMeasurable.mul hm)
    filter_upwards with z
    change ‖d.weight t z.1 z.2 ^ b * f t z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (d.weight_pos t _ _).le b)
      (h.gas_nonneg t ht _ _))]
    exact hle z
  exact ⟨hi, (integral_mono hi hbound.integrable hle).trans hbound.le⟩

/-- Equation `eq:mom` for the limiting solution. The coefficient is uniform
in the regularisation and in an optional additional velocity cutoff. -/
theorem spatial_moment (hi : ∀ i x v, F i 0 x v ≤ datum p ε x v) (b : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (fun z : Vel × Vel => H t z.1 z.2 ^ b * f t z.1 z.2)
      (propagated p γ A (spatialCoeff p (2 * ⌈b⌉₊ + 4) * weightMass p)
        μ .spatial ⌈b⌉₊ * ε) volume := by
  apply h.moment .spatial b _ ht
  intro i
  obtain ⟨j, ν, Q, _, _, hi'⟩ := h.approx i
  exact hi'.initial_spatial _ h.positive.le (hi i)

/-- Arbitrary velocity moments at fixed truncation radius. -/
theorem velocity_moment {R : ℝ} (hR : 0 < R)
    (hi : ∀ i x v, F i 0 x v ≤ truncated p ε R 0 x v) (b : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (fun z : Vel × Vel => bracket z.2 ^ b * f t z.1 z.2)
      (propagated p γ A (velocityCoeff p R (2 * ⌈b⌉₊ + 4) * weightMass p)
        μ .velocity ⌈b⌉₊ * ε) volume := by
  have h₀ (i : ℕ) : IntegralBound (momentDensity (F i) .velocity ⌈b⌉₊ 0)
      (velocityCoeff p R (2 * ⌈b⌉₊ + 4) * weightMass p * ε) volume := by
    obtain ⟨j, ν, Q, _, _, hi'⟩ := h.approx i
    exact hi'.initial_velocity _ h.positive hR (hi i)
  simpa only [Mode.weight_velocity] using h.moment .velocity b h₀ ht

/-- All H moments, in the form needed for interpolation. -/
theorem spatial_all (hi : ∀ i x v, F i 0 x v ≤ datum p ε x v) :
    AllMoments f H := by
  intro b
  refine ⟨propagated p γ A (spatialCoeff p (2 * b + 4) * weightMass p) μ .spatial b * ε,
    fun t ht => ?_⟩
  simpa only [Real.rpow_natCast, Nat.ceil_natCast] using h.spatial_moment hi b ht

/-- All V moments, in the form needed for interpolation. -/
theorem velocity_all {R : ℝ} (hR : 0 < R)
    (hi : ∀ i x v, F i 0 x v ≤ truncated p ε R 0 x v) :
    AllMoments f (fun _ _ v => bracket v) := by
  intro b
  refine ⟨propagated p γ A (velocityCoeff p R (2 * b + 4) * weightMass p)
    μ .velocity b * ε, fun t ht => ?_⟩
  simpa only [Real.rpow_natCast, Nat.ceil_natCast] using h.velocity_moment hR hi b ht

end Family
end Boltzmann.Povzner
