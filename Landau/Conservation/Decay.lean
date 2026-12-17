module

public import Landau.Conservation.Invariant
public import Landau.Data.Localisation

/-!
# Velocity decay needed for the conservation proof

Section 4.1, the local integration by parts for (1.1) (`eq:Landau`).
`Slice` requires only the first two derivatives to be bounded after
weighting by `1 + ‖v‖²` and dividing by the integrable localisation Φ.
All constants may depend on the fixed position and time. This suffices
for the polynomial tests, products with bounded coefficients, and Fubini.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Landau.Conservation

/-- A continuous coefficient uniformly bounded on velocity space. -/
structure BoundedCoefficient (f : Vel → ℝ) : Prop where
  /-- Continuity everywhere, including at zero. -/
  continuous : Continuous f
  /-- Uniform bound, possibly depending on the regularisation scale. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |f v| ≤ C

/-- A continuous scalar field dominated by a constant times Φ. -/
structure Decays (f : Vel → ℝ) : Prop where
  /-- Continuity ensures absolute measurability. -/
  continuous : Continuous f
  /-- Comparison by an integrable, bounded function. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |f v| ≤ C * Phi v

/-- Decay remains after testing with one quadratic invariant. -/
structure WeightedDecay (f : Vel → ℝ) : Prop where
  /-- Continuity of the slice or of its derivative. -/
  continuous : Continuous f
  /-- Weighted decay before the test is inserted. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, bracket v ^ 2 * |f v| ≤ C * Phi v

/-- Regularity and decay at fixed position and time, proved below for
the profiles in §3. -/
structure Slice (h : Vel → ℝ) : Prop where
  /-- Smooth velocity dependence. -/
  smooth : ContDiff ℝ ∞ h
  /-- Decay of the values. -/
  value : WeightedDecay h
  /-- Decay of the first derivatives. -/
  first : ∀ i, WeightedDecay (first h i)
  /-- Decay of the second derivatives. -/
  second : ∀ i j, WeightedDecay (second h i j)

namespace BoundedCoefficient

variable {f g : Vel → ℝ}

/-- A constant coefficient. -/
theorem const (c : ℝ) : BoundedCoefficient (fun _ => c) :=
  ⟨continuous_const, |c|, abs_nonneg _, fun _ => le_rfl⟩

/-- Translating the argument preserves a uniform bound. -/
theorem shift (hf : BoundedCoefficient f) (w : Vel) : BoundedCoefficient (fun v => f (v - w)) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  exact ⟨hf.continuous.comp (continuous_id.sub continuous_const), A, ha, fun _ => h _⟩

/-- Products of bounded coefficients. -/
theorem mul (hf : BoundedCoefficient f) (hg : BoundedCoefficient g) :
    BoundedCoefficient (fun v => f v * g v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  obtain ⟨B, hb, k⟩ := hg.bound
  refine ⟨hf.continuous.mul hg.continuous, A * B, mul_nonneg ha hb, fun v => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h v) (k v) (abs_nonneg _) ha

/-- Differences of bounded coefficients. -/
theorem sub (hf : BoundedCoefficient f) (hg : BoundedCoefficient g) :
    BoundedCoefficient (fun v => f v - g v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  obtain ⟨B, hb, k⟩ := hg.bound
  exact ⟨hf.continuous.sub hg.continuous, A + B, add_nonneg ha hb,
    fun v => (abs_sub _ _).trans (add_le_add (h v) (k v))⟩

end BoundedCoefficient

namespace Decays

variable {f g : Vel → ℝ}

/-- A decaying field is bounded. -/
theorem bounded (hf : Decays f) : BoundedCoefficient f := by
  obtain ⟨A, ha, h⟩ := hf.bound
  exact ⟨hf.continuous, A, ha, fun v =>
    (h v).trans (mul_le_of_le_one_right ha (Phi_le_one v))⟩

/-- A decaying field is integrable. -/
theorem integrable (hf : Decays f) : Integrable f := by
  obtain ⟨A, _, h⟩ := hf.bound
  exact (integrable_Phi.const_mul A).mono' hf.continuous.aestronglyMeasurable
    (.of_forall fun v => h v)

/-- Adding decaying scalar fields preserves the decay. -/
theorem add (hf : Decays f) (hg : Decays g) : Decays (fun v => f v + g v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  obtain ⟨B, hb, k⟩ := hg.bound
  refine ⟨hf.continuous.add hg.continuous, A + B, add_nonneg ha hb, fun v => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h v) (k v))

/-- Subtracting decaying scalar fields preserves the decay. -/
theorem sub (hf : Decays f) (hg : Decays g) : Decays (fun v => f v - g v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  obtain ⟨B, hb, k⟩ := hg.bound
  refine ⟨hf.continuous.sub hg.continuous, A + B, add_nonneg ha hb, fun v => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h v) (k v))

/-- Multiplication by a bounded coefficient preserves the decay. -/
theorem coeff_mul (hg : BoundedCoefficient g) (hf : Decays f) :
    Decays (fun v => g v * f v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  obtain ⟨B, hb, k⟩ := hg.bound
  refine ⟨hg.continuous.mul hf.continuous, B * A, mul_nonneg hb ha, fun v => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (k v) (h v) (abs_nonneg _) hb

/-- Multiplication by a fixed scalar. -/
theorem const_mul (c : ℝ) (hf : Decays f) : Decays (fun v => c * f v) :=
  hf.coeff_mul (BoundedCoefficient.const c)

/-- A finite sum over coordinates preserves the decay. -/
theorem sum {F : Fin 3 → Vel → ℝ} (h : ∀ j, Decays (F j)) :
    Decays (fun v => ∑ j, F j v) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Decays

namespace WeightedDecay

variable {f : Vel → ℝ}

/-- Dropping the quadratic weight gives the integrable decay. -/
theorem decays (hf : WeightedDecay f) : Decays f := by
  obtain ⟨A, ha, h⟩ := hf.bound
  exact ⟨hf.continuous, A, ha, fun v =>
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_bracket v))).trans (h v)⟩

/-- Inserting a collision invariant preserves integrable decay. -/
theorem test (hf : WeightedDecay f) (p : Invariant) : Decays (fun v => p.test v * f v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  refine ⟨p.continuous_test.mul hf.continuous, A, ha, fun v => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (p.abs_test_le v) (abs_nonneg _)).trans (h v)

/-- Inserting one gradient coordinate of an invariant. -/
theorem grad (hf : WeightedDecay f) (p : Invariant) (i : Fin 3) :
    Decays (fun v => p.grad i v * f v) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  refine ⟨(p.continuous_grad _).mul hf.continuous, A, ha, fun v => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (p.abs_grad_le _ v) (abs_nonneg _)).trans (h v)

end WeightedDecay
end Landau.Conservation
