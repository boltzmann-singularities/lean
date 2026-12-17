module

public import Landau.Singularity.SplitErrors

/-!
# Replacing the solution by the datum in the leading coefficient

Section 4.5. A second spatial derivative of the diffusion matrix
differs from the corresponding derivative of the incoming matrix
by o(H₂*). All bounds are independent of the phase point. The same
argument works for any additional unscaled Z derivatives.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {n : ℕ} {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Integrability for individual entries of the differentiated matrix. -/
theorem word_entry_integrable {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {F : Phase → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N F)
    (I : Word n) (q : Phase) (i j : Fin 3) :
    Integrable (fun u => K u i j * mixed I 1 F (shift s q u)) :=
  (hasPotential_mixed_at hs hf hb I 1 q).entry
    ((mixed_smooth I 1 hf).continuous.measurable.comp (continuous_shift s q).measurable) i j

/-- Subtract inside the absolutely convergent integral. -/
theorem Aword_error_eq (hg : Controlled ε C g) (I : Word n) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (i j : Fin 3) :
    Aword (1 - t) (g t) I i j q - Aword (1 - t) initial I i j q =
      ∫ u, K u i j * (mixed I 1 (g t) (shift (1 - t) q u) -
        mixed I 1 initial (shift (1 - t) q u)) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k (1 - t) N (g t) :=
    fun k => ⟨C k, hg.norm k _ ht⟩
  simp only [Aword, mixed_diffusion_at hs (hg.smooth _ ht) hb,
    mixed_diffusion_at hs smooth_initial (initial_bounds hs), mul_sub]
  exact (integral_sub (word_entry_integrable hs (hg.smooth _ ht) hb I q i j)
    (word_entry_integrable hs smooth_initial (initial_bounds hs) I q i j)).symm

/-- The quantitative uniform estimate with a small constant in front
of H₂*. The other constant can depend on that choice. -/
theorem Aword_error_le (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ (q : Phase) (i j : Fin 3),
      |Aword (1 - t) (g t) I i j q - Aword (1 - t) initial I i j q| ≤
        δ * Hstar 2 (1 - t) + A * Lambda (1 - t) ^ 5 := by
  have hd : 0 < δ / (32 * π) := by positivity
  obtain ⟨A, hA, ha⟩ := split_mixed hg I hI hd
  refine ⟨A * baseCost, mul_nonneg hA baseCost_pos.le, fun t ht q i j => ?_⟩
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hm := (mixed_smooth I 1 (hg.smooth _ ht)).continuous.measurable.sub
    (mixed_smooth I 1 smooth_initial).continuous.measurable
  rw [Aword_error_eq hg I ht]
  have hB : 0 ≤ A * Lambda (1 - t) ^ 4 := by positivity
  refine (entry_convolution hs q (by decide : (2 : ℕ) ∈ Icc 1 3) hd.le hB hm (ha t ht)
    i j).2.trans_eq ?_
  rw [← mul_assoc (δ / (32 * π)), div_mul_cancel₀ _ (by positivity : 32 * π ≠ 0)]
  ring

variable {α : Type*} {l : Filter α} {t : α → ℝ}

/-- Small-o replacement of the second spatial matrix derivative by the
incoming one along any family of phase points. -/
theorem tendsto_Aword_error (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    (ht : Tendsto t l (𝓝[<] 1)) (q : α → Phase) (i j : Fin 3) :
    Tendsto (fun a => (Aword (1 - t a) (g (t a)) I i j (q a) -
      Aword (1 - t a) initial I i j (q a)) / Hstar 2 (1 - t a)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨A, _, ha⟩ := Aword_error_le hg I hI (half_pos hδ)
  have h := ((tendsto_Lambda_pow_div_Hstar 5).comp
    (tendsto_remaining_time.comp ht)).const_mul A
  rw [mul_zero] at h
  filter_upwards [ht.eventually eventually_preFocus,
    h.eventually (gt_mem_nhds (half_pos hδ))] with a ha' hΛ
  have hp := Hstar_pos 2 (1 - t a)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (ha _ ha' (q a) i j) hp.le).trans_lt ?_
  rw [add_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc]
  change A * (Lambda (1 - t a) ^ 5 / Hstar 2 (1 - t a)) < δ / 2 at hΛ
  linarith only [hΛ]

/-- The corresponding trace error also tends to zero. -/
theorem tendsto_trWord_error (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    (ht : Tendsto t l (𝓝[<] 1)) (q : α → Phase) :
    Tendsto (fun a => (trWord (1 - t a) (g (t a)) I (q a) -
      trWord (1 - t a) initial I (q a)) / Hstar 2 (1 - t a)) l (𝓝 0) := by
  simpa only [trWord, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_Aword_error hg I hI ht q i i)

/-- Uniform boundedness of normalized matrix entries. -/
theorem eventually_Aword_le (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    (ht : Tendsto t l (𝓝[<] 1)) (q : α → Phase) (i j : Fin 3) :
    ∀ᶠ a in l, |Aword (1 - t a) (g (t a)) I i j (q a) / Hstar 2 (1 - t a)| ≤
      1 + initialCost n := by
  have h := (tendsto_Aword_error hg I hI ht q i j).abs
  rw [abs_zero] at h
  filter_upwards [ht.eventually eventually_preFocus, h.eventually (gt_mem_nhds zero_lt_one)]
    with a ha he
  have hs : 1 - t a ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_le_self _ ha.1⟩
  have hb := initial_Aword_le hs I (by rw [hI]; decide) (q a) i j
  rw [hI] at hb
  have hp := Hstar_pos 2 (1 - t a)
  rw [sub_div] at he
  have hi : |Aword (1 - t a) initial I i j (q a) / Hstar 2 (1 - t a)| ≤ initialCost n := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hb
  have hbnd := abs_sub_le (Aword (1 - t a) (g (t a)) I i j (q a) / Hstar 2 (1 - t a))
    (Aword (1 - t a) initial I i j (q a) / Hstar 2 (1 - t a)) 0
  rw [sub_zero, sub_zero] at hbnd
  exact hbnd.trans (add_le_add he.le hi)

end Landau.Singularity
