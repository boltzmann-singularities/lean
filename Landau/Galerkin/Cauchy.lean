module

public import Landau.Galerkin.RhsBound
public import Landau.Galerkin.Embedding

/-!
# Cauchy estimates for the Fourier solutions on a closed slab

The energy estimate for the difference costs no derivatives of that
difference. The projection errors are small at every order. The embedding
on a closed cube consequently gives uniform convergence, including on the
boundary and at both time endpoints, without a subsequence.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff

namespace Landau.Galerkin.Slab

variable {a b : ℝ} {K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F : ℝ → Phase → ℝ} {c : Cube} {U : ℕ → ℝ → Phase → ℝ}
  (H : Slab a b K V F) (hK : K ⊆ interior c.region)
  (hu : ∀ n, GalerkinSolution (c.fourier n) a b V F (U n))

include H hK hu

/-- Cauchy criterion in squared Sobolev energy, uniformly in time. -/
theorem cauchy_energy (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ p ≥ N, ∀ t ∈ Icc a b, energySq c.region m (U n t - U p t) < δ := by
  obtain ⟨C, hC, hc⟩ := H.compare c.compact (hK.trans interior_subset) m
  let M := δ / 2 / C
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (H.remainder_uniform hK hu m) M hM)
  have h (n : ℕ) (hn : N ≤ n) (t : ℝ) (ht : t ∈ Icc a b) :
      energySq c.region m (remainder (c.fourier n) V F (U n) t) ≤ M := by
    have hx := hN n hn t ht
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (energySq_nonneg _ _ _)] at hx
    exact hx.le
  refine ⟨N, fun n hn p hp t ht =>
    (hc (hu n) (hu p) hM.le (h n hn) (h p hp) t ht).trans_lt ?_⟩
  rw [show C * M = δ / 2 by unfold M; field_simp]
  exact half_lt_self hδ

/-- Every spatial word of the projected solution is uniformly Cauchy. -/
theorem cauchy {k : ℕ} (I : Word k) :
    UniformCauchySeqOn (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2)
      atTop (Icc a b ×ˢ c.region) := by
  obtain ⟨C, hC, hc⟩ := c.embedding k
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := H.cauchy_energy hK hu (k + 6) (show 0 < ε ^ 2 / C by positivity)
  refine ⟨N, ?_⟩
  rintro n hn p hp ⟨t, x⟩ ⟨ht, hx⟩
  have h := (hu n).regular.smooth t ht
  have h' := (hu p).regular.smooth t ht
  rw [Real.dist_eq, ← Bernstein.mixed_sub I 1 h h']
  refine lt_of_pow_lt_pow_left₀ 2 hε.le
    ((hc _ (h.sub h') (Bernstein.indexOf le_rfl I) x hx).trans_lt ?_)
  exact (mul_lt_mul_of_pos_left (hN n hn p hp t ht) hC).trans_eq (by field_simp)

/-- The residual tends uniformly to zero along with all its spatial derivatives. -/
theorem remainder_words {k : ℕ} (I : Word k) :
    TendstoUniformlyOn (fun n (z : ℝ × Phase) =>
      mixed I 1 (remainder (c.fourier n) V F (U n) z.1) z.2)
      (fun _ => 0) atTop (Icc a b ×ˢ c.region) := by
  obtain ⟨C, hC, hc⟩ := c.embedding k
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (H.remainder_uniform hK hu (k + 6))
    (ε ^ 2 / C) (by positivity)] with n hn
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have h := hn t ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (energySq_nonneg _ _ _)] at h
  rw [Real.dist_eq, zero_sub, abs_neg]
  have hs := (H.remainder_smooth c.compact (c.fourier n) (hu n).regular).smooth t ht
  refine lt_of_pow_lt_pow_left₀ 2 hε.le
    ((hc _ hs (Bernstein.indexOf le_rfl I) x hx).trans_lt ?_)
  exact (mul_lt_mul_of_pos_left h hC).trans_eq (by field_simp)

end Landau.Galerkin.Slab
