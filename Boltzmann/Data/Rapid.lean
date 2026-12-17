module

public import Boltzmann.Data.Rapid.Interpolation
public import Boltzmann.Estimates

/-!
# Rapid phase decay from moment propagation

The regularity argument after `eq:mom` (5.1) uses smoothness and bounded phase
derivatives. Under these conditions the propagated moments imply uniform rapid
decay of every phase tensor in H. For fixed velocity cutoff they also give rapid
decay in V. The moment argument only requires pointwise convergence.

The abstract implication is `rapid_of_moments`. Its two applications are
`Family.rapid_H` and `Family.rapid_V`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Set
open scoped ContDiff

/-- Pointwise interpolation followed by induction on the order of the tensor. -/
theorem rapid_of_moments {f : Gas} (d : Mode)
    (hf0 : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hb : ∀ j : ℕ, ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j f t x v‖ ≤ B)
    (hm : AllMoments f d.weight) : Rapid f d.weight := by
  intro j
  induction j with
  | zero =>
    intro N
    obtain ⟨C, hC⟩ := hm (7 * N)
    obtain ⟨B, hB⟩ := hb 1
    have hB0 := (norm_nonneg _).trans (hB 0 (by norm_num) 0 0)
    let D := B + (3 ^ (7 * N) * C) / unitVolume
    refine ⟨|D| + 1, by positivity, ?_⟩
    intro t ht z
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf0 _ ht _ _)]
    apply le_trans _ ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
    apply pointwise_decay d N ht ((hf _ ht).differentiable (by simp))
      (fun _ => hf0 _ ht _ _) hB0 _ (hC t ht)
    intro w
    rw [← norm_iteratedFDeriv_one]
    exact hB t ht w.1 w.2
  | succ j ih =>
    intro N
    obtain ⟨B, hB⟩ := hb (j + 2)
    have hB0 := (norm_nonneg _).trans (hB 0 (by norm_num) 0 0)
    obtain ⟨C, hC0, hC⟩ := ih (2 * N)
    refine ⟨2 * (3 ^ (2 * N) * C) + B, by positivity, ?_⟩
    intro t ht z
    exact next_decay d ht (hf _ ht) j N hB0 hC0.le (fun w => hB t ht w.1 w.2)
      (hC t ht) z

/-- The phase estimates in `eq:approx` at time order zero imply all the
unweighted derivative bounds needed in the interpolation argument. -/
theorem rapid_of_approximation {p ε : ℝ} {f g : Gas} {K : ℕ} {C : ℕ → ℝ}
    (d : Mode) (hp : 0 ≤ p) (hε : 0 < ε)
    (hf0 : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (ha : Approximation p ε K C f g) (hm : AllMoments f d.weight) : Rapid f d.weight := by
  apply rapid_of_moments d hf0 hf _ hm
  intro j
  refine ⟨|C j * ε|, ?_⟩
  intro t ht x v
  have h := (ha.bounds hε (Nat.zero_le K) j ht x v).1
  rw [slabD_zero, pow_zero, mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (W_pos _ _ _ _).le).trans
    (mul_le_of_le_one_right (abs_nonneg _) (W_le_one hp _ _ _)))

namespace Family

variable {p γ A ε : ℝ} {μ : Measure ℝ} {F : ℕ → Gas} {f : Gas}
  (h : Family p γ A ε μ F f)

include h

/-- Rapid decay of each tensor in the transported spatial bracket. -/
theorem rapid_H (hi : ∀ i x v, F i 0 x v ≤ datum p ε x v)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hb : ∀ j : ℕ, ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j f t x v‖ ≤ B) :
    Rapid f H :=
  rapid_of_moments .spatial h.gas_nonneg hf hb (h.spatial_all hi)

/-- With Gaussian velocity cutoff all phase tensors decay rapidly in velocity. -/
theorem rapid_V {R : ℝ} (hR : 0 < R) (hi : ∀ i x v, F i 0 x v ≤ truncated p ε R 0 x v)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hb : ∀ j : ℕ, ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j f t x v‖ ≤ B) :
    Rapid f (fun _ _ v => bracket v) := by
  rw [← Mode.weight_velocity]
  apply rapid_of_moments .velocity h.gas_nonneg hf hb
  rw [Mode.weight_velocity]
  exact h.velocity_all hR hi

end Family
end Boltzmann.Povzner
