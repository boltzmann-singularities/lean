module

public import Landau.Galerkin.Uniform
public import Landau.Galerkin.Tail

/-!
# Uniform Sobolev estimates for Fourier tails

The Fourier tail in §3.1 also tends to zero for data depending on the
frequency cutoff whenever the next energy stays bounded. Summing the H¹
estimate for the differentiated fields counts each positive order word
at most twice. Thus one constant works at every differentiation order.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped ContDiff

namespace Landau.Galerkin
open Bernstein (Index mixed_zero mixed_smooth mixed_cons directional prepend)

variable {Q : Set Phase} {u : Phase → ℝ}

private theorem sum_prepend (n : ℕ) (u : Phase → ℝ) (x : Phase) :
    (∑ I : Word (n + 1), mixed I 1 u x ^ 2) =
      ∑ I : Word n, ∑ d : Direction, mixed (prepend d I) 1 u x ^ 2 := by
  let e : Direction × Word n ≃ Word (n + 1) :=
    Fin.consEquiv (n := n) (fun _ => Direction)
  rw [← e.sum_comp (fun I => mixed I 1 u x ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Split off the empty word and recover all other words by adding
one initial direction to a word of lower order. -/
theorem energy_succ (m : ℕ) (hu : ContDiff ℝ ∞ u) (x : Phase) :
    energy (m + 1) u x = u x ^ 2 +
      ∑ i : Index m, ∑ d : Direction, directional (dir 1 d) (mixed i.2 1 u) x ^ 2 := by
  simp only [energy, Index, Fintype.sum_sigma]
  rw [Fin.sum_univ_succ]
  congr 1
  · change (∑ I : Word 0, mixed I 1 u x ^ 2) = _
    rw [Fintype.sum_unique, mixed_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, sum_prepend, mixed_cons _ _ _ hu]

/-- The first-order energy has exactly one term for the value
and one for each coordinate derivative. -/
theorem energy_one (hu : ContDiff ℝ ∞ u) (x : Phase) :
    energy 1 u x = u x ^ 2 + ∑ d : Direction, directional (dir 1 d) u x ^ 2 := by
  rw [energy_succ 0 hu]
  simp [Index, Fintype.sum_sigma, Word, mixed_zero]

/-- Increasing the maximal length keeps every term and adds squares. -/
theorem energy_le_succ (m : ℕ) (u : Phase → ℝ) (x : Phase) :
    energy m u x ≤ energy (m + 1) u x := by
  simp only [energy, Index, Fintype.sum_sigma]
  rw [Fin.sum_univ_castSucc (n := m + 1)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Counting each ordered word of intermediate length twice and
each extreme length once controls the sum of the first-order energies. -/
theorem energy_sum_le (m : ℕ) (hu : ContDiff ℝ ∞ u) (x : Phase) :
    (∑ i : Index m, energy 1 (mixed i.2 1 u) x) ≤ 2 * energy (m + 1) u x := by
  simp_rw [energy_one (mixed_smooth _ _ hu), Finset.sum_add_distrib]
  rw [two_mul]
  refine add_le_add (energy_le_succ m u x) ?_
  rw [energy_succ m hu]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The integrated H¹ energies of all words of length at most m are
bounded by twice the next energy, uniformly in m. -/
theorem energySq_sum_le (hQ : IsCompact Q) (m : ℕ) (hu : ContDiff ℝ ∞ u) :
    (∑ i : Index m, energySq Q 1 (mixed i.2 1 u)) ≤ 2 * energySq Q (m + 1) u := by
  have hi (i : Index m) (_ : i ∈ Finset.univ) :
      IntegrableOn (energy 1 (mixed i.2 1 u)) Q :=
    energy_integrable _ hQ (mixed_smooth _ _ hu)
  unfold energySq
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ hi)
    ((energy_integrable _ hQ hu).const_mul 2) (energy_sum_le m hu)

/-- An H¹ tail bound for an orthogonal projector gives bounds for all
higher-order tails with a constant independent of the order. -/
theorem Projector.Spectral.tail {P : Projector Q} (hP : P.Spectral)
    (hQ : IsCompact Q) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ v : Phase → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ interior Q →
      (∫ x in Q, (P.apply v x - v x) ^ 2) ≤ A * energySq Q 1 v)
    (m : ℕ) (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ interior Q) :
    energySq Q m (P.apply u - u) ≤ A * (2 * energySq Q (m + 1) u) := by
  rw [hP.energy_error hQ m hu hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energySq_sum_le hQ m hu) hA)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ht _ (mixed_smooth i.2 1 hu)
    ((Cube.mixed_support i.2 1 hu).trans hs)

/-- One Fourier tail constant works at all orders. In particular it
depends on the chart of the phase box alone. -/
theorem projection_tail_all (c : Cube) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m N : ℕ), 0 < N →
      ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → tsupport u ⊆ interior c.region →
        energySq c.region m ((c.fourier N).apply u - u) ≤
          C / (N : ℝ) ^ 2 * energySq c.region (m + 1) u := by
  obtain ⟨C,hC,h⟩ := c.fourier_tail
  refine ⟨2 * C, by positivity, ?_⟩
  intro m N hN u hu hs
  have hA : 0 ≤ C / (N : ℝ) ^ 2 := by positivity
  refine ((c.fourier_spectral N).tail c.compact hA (h N hN) m hu hs).trans_eq ?_
  ring

/-- The squared error in order m decays as the inverse squared
frequency radius times the next squared Sobolev norm. -/
theorem projection_tail (c : Cube) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → tsupport u ⊆ interior c.region →
        energySq c.region m ((c.fourier N).apply u - u) ≤
          C / (N : ℝ) ^ 2 * energySq c.region (m + 1) u := by
  obtain ⟨C,hC,h⟩ := projection_tail_all c
  exact ⟨C,hC,h m⟩

/-- Convergence for inputs varying with both cutoff and an arbitrary
parameter. A uniform bound on the next energy suffices. -/
theorem projection_tail_uniform (c : Cube) (m : ℕ) {ι : Type*} {s : Set ι}
    {U : ℕ → ι → Phase → ℝ}
    (hu : ∀ n, ∀ t ∈ s, ContDiff ℝ ∞ (U n t))
    (hs : ∀ n, ∀ t ∈ s, tsupport (U n t) ⊆ interior c.region)
    {M : ℝ} (hb : ∀ n, ∀ t ∈ s, energySq c.region (m + 1) (U n t) ≤ M) :
    TendstoUniformlyOn (fun n t => energySq c.region m
      ((c.fourier n).apply (U n t) - U n t)) (fun _ => 0) atTop s := by
  obtain ⟨C,hC,h⟩ := projection_tail c m
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C / (n : ℝ) ^ 2 * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hn.const_div_atTop C).mul_const M
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hδ)] with n hn hn'
  intro t ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (energySq_nonneg _ _ _)]
  exact (h n hn _ (hu n t ht) (hs n t ht)).trans_lt
    ((mul_le_mul_of_nonneg_left (hb n t ht) (by positivity : 0 ≤ C / (n : ℝ) ^ 2)).trans_lt hn')

end Landau.Galerkin
