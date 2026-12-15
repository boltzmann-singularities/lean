module

public import BoltzmannBlowup.Fluid.Pulse.Scale

/-!
# Uniform estimates on partial sums near the focusing time

In `eq:free` and `sec:conclude` we first bound finite sums of rescaled
shells, then use lower semicontinuity when removing the upper cutoff.
`SmallSums` expresses exactly the order of limits needed in that
argument. The summable and geometric criteria separate fixed shells
from the tail.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

/-- Smallness of all sufficiently long partial sums at times close to T. -/
def SmallSums (T : ℝ) (N : ℕ) (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ t in 𝓝[<] T, ∀ᶠ J in atTop,
    ∑ k ∈ Finset.range J, f t (N+k) ≤ δ

variable {T : ℝ} {N : ℕ} {f g : ℝ → ℕ → ℝ}

/-- Addition of two independently estimated errors. -/
theorem SmallSums.add (hf : SmallSums T N f) (hg : SmallSums T N g) :
    SmallSums T N (fun t n => f t n + g t n) := by
  intro δ hδ
  filter_upwards [hf (δ/2) (half_pos hδ), hg (δ/2) (half_pos hδ)] with t ht hu
  filter_upwards [ht, hu] with J hJ hK
  rw [Finset.sum_add_distrib]
  exact (add_le_add hJ hK).trans_eq (add_halves _)

/-- Domination for large times and all summands in the prescribed range. -/
theorem SmallSums.mono (hg : SmallSums T N g)
    (h : ∀ᶠ t in 𝓝[<] T, ∀ n ≥ N, f t n ≤ g t n) : SmallSums T N f := by
  intro δ hδ
  filter_upwards [hg δ hδ, h] with t ht hu
  filter_upwards [ht] with J hJ
  exact (Finset.sum_le_sum fun k _ => hu _ (Nat.le_add_right N k)).trans hJ

/-- Split the sum at an index determined only by the desired accuracy. -/
theorem smallSums_of_tail
    (hfixed : ∀ n ≥ N, Tendsto (fun t => f t n) (𝓝[<] T) (𝓝 0))
    (htail : ∀ δ > (0:ℝ), ∃ m : ℕ, ∀ᶠ t in 𝓝[<] T, ∀ J,
      ∑ k ∈ Finset.range J, f t (N+m+k) ≤ δ) : SmallSums T N f := by
  intro δ hδ
  obtain ⟨m, hm⟩ := htail (δ/2) (half_pos hδ)
  have hp : Tendsto (fun t => ∑ k ∈ Finset.range m, f t (N+k)) (𝓝[<] T) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := fun k t => f t (N+k)) (a := fun _ => (0:ℝ))
        (Finset.range m) fun k _ => hfixed _ (Nat.le_add_right N k))
  filter_upwards [hm, hp.eventually (gt_mem_nhds (half_pos hδ))] with t ht hu
  filter_upwards [eventually_ge_atTop m] with J hJ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hJ
  rw [Finset.sum_range_add]
  simp only [← Nat.add_assoc]
  exact (add_le_add hu.le (ht j)).trans_eq (add_halves _)

/-- The summable majorant criterion. -/
theorem smallSums_of_summable {a : ℕ → ℝ}
    (hfixed : ∀ n ≥ N, Tendsto (fun t => f t n) (𝓝[<] T) (𝓝 0))
    (ha : Summable a) (hpos : ∀ n, 0 ≤ a n)
    (hdom : ∀ᶠ t in 𝓝[<] T, ∀ n ≥ N, f t n ≤ a n) : SmallSums T N f := by
  apply smallSums_of_tail hfixed
  intro δ hδ
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_sum_nat_add a).eventually (gt_mem_nhds hδ))
  refine ⟨m, ?_⟩
  filter_upwards [hdom] with t ht J
  have hsum := (summable_nat_add_iff (N+m)).mpr ha
  refine le_trans ?_ ((hsum.sum_le_tsum (Finset.range J) (fun _ _ => hpos _)).trans
    (hm _ (Nat.le_add_left m N)).le)
  exact Finset.sum_le_sum fun k _ => by
    rw [Nat.add_comm k]
    exact ht _ (by omega)

/-- Geometric spacing is sufficient in place of a summable majorant
if the individual approximation errors vanish. -/
theorem smallSums_of_weight {w : ℝ → ℕ → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hfixed : ∀ n ≥ N, Tendsto (fun t => f t n) (𝓝[<] T) (𝓝 0))
    (ha : Tendsto a atTop (𝓝 0)) (hC : 0 < C)
    (hweight : ∀ t < T, ∀ M J, ∑ k ∈ Finset.range J, w t (M+k) ≤ C)
    (hpos : ∀ t < T, ∀ n, 0 ≤ w t n)
    (hdom : ∀ t < T, ∀ n ≥ N, f t n ≤ w t n * a n) : SmallSums T N f := by
  apply smallSums_of_tail hfixed
  intro δ hδ
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds (div_pos hδ hC)))
  refine ⟨m, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht J
  have hw := mul_le_mul_of_nonneg_right (hweight t ht (N+m) J) (div_pos hδ hC).le
  rw [Finset.sum_mul, mul_div_cancel₀ _ hC.ne'] at hw
  exact (Finset.sum_le_sum fun k _ =>
    (hdom t ht (N+m+k) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hm _ (by omega : m ≤ N+m+k)).le (hpos t ht _))).trans hw

end BoltzmannBlowup.Fluid.Pulse
