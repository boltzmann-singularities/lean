module

public import Boltzmann.Data.CutoffError
public import Boltzmann.Data.Sobolev

/-!
# Convergence of the Schwartz data in every phase Sobolev norm

This file gives a quantitative approximation result for the free profiles of §6.
The constant is uniform in both R and ε, and the Sobolev distance on the whole
time slab is O(ε/R²). We use the commuted-word estimate and the Fourier bound from
Theorem 1 (`theo:main` (ii)).

The conclusions are `free_sobolev_bound`, `truncated_sobolev_error` and
`truncated_sobolev_tendsto`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A family with a common envelope at all word orders has a uniform
Sobolev bound, linear in the size function d. -/
theorem sobolev_of_words {α : Type*} {F : α → Gas} {d : α → ℝ} {p a : ℝ}
    (hp : 3 < p) (ha : 0 ≤ a) (hd : ∀ i, 0 ≤ d i) (hs : PhaseSmooth F)
    (hw : ∀ I, Envelope (fun i t x v => d i * W p t x v) (fun i => word I (F i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 2,
      MemSobolev a (fun z => F i t z.1 z.2) ∧
      phaseNorm a (fun z => F i t z.1 z.2) ≤ C * d i := by
  choose A hA hb using phaseD_envelope
    (fun i t x v => mul_nonneg (hd i) (W_pos p t x v).le) hs hw
  let n := ⌈2 * a + 4⌉₊
  let M := frequencyBound p n A * Real.sqrt (∫ w, frequencyTail w)
  refine ⟨|M| + 1, by positivity, fun i t ht => ?_⟩
  have h := sobolev_slice_of_W hp ha (Nat.le_ceil _) (hs i t ht)
    (fun j => mul_nonneg (hA j) (hd i)) (fun j z => by
      rw [mul_assoc]
      exact hb j i t ht z.1 z.2)
  refine ⟨h.1, h.2.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) (hd i))
  unfold M n frequencyBound
  exact le_of_eq (by ring)

variable {p ε a : ℝ}

/-- The unified family of free profiles, indexed by positive amplitude
and arbitrary inverse radius, satisfies all the word bounds. -/
theorem Initial.model_envelope (hp : 5 < p) (I : List TransportField) :
    Envelope (fun (i : Ioi (0 : ℝ) × ℝ) t x v => (i.1 : ℝ) * W p t x v)
      (fun i => word I (Initial.model p i.1 i.2)) := by
  obtain ⟨C, hC, hb⟩ := Initial.word_bound hp I
  refine ⟨C, hC.le, fun i t _ x v => ?_⟩
  rw [← mul_assoc]
  exact hb _ i.1.property _ _ _ _

/-- The same uniform estimate works in every nonnegative Sobolev order
for the free profile and each truncation. -/
theorem free_sobolev_bound (hp : 5 < p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (0 : ℝ) 2,
      (MemSobolev a (fun z => free p ε t z.1 z.2) ∧
        phaseNorm a (fun z => free p ε t z.1 z.2) ≤ C * ε) ∧
      ∀ R : ℝ, MemSobolev a (fun z => truncated p ε R t z.1 z.2) ∧
        phaseNorm a (fun z => truncated p ε R t z.1 z.2) ≤ C * ε := by
  obtain ⟨C, hC, hb⟩ := sobolev_of_words (show 3 < p by linarith) ha
    (F := fun (i : Ioi (0 : ℝ) × ℝ) => Initial.model p i.1 i.2)
    (d := fun i => i.1) (fun i => i.1.property.le)
    (fun _ t _ => Initial.model_smooth _ _ _ t) (Initial.model_envelope hp)
  refine ⟨C, hC, fun ε he t ht => ⟨?_, fun R => ?_⟩⟩
  · simpa only [Initial.model_zero] using hb (⟨ε, he⟩, 0) t ht
  · simpa only [Initial.model_inv] using hb (⟨ε, he⟩, R⁻¹) t ht

/-- Quantitative approximation by the profiles in §6 at every phase Sobolev order. -/
theorem truncated_sobolev_error (hp : 5 < p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ R, ∀ t ∈ Icc (0 : ℝ) 2,
      MemSobolev a (fun z => truncated p ε R t z.1 z.2 - free p ε t z.1 z.2) ∧
        phaseNorm a (fun z => truncated p ε R t z.1 z.2 - free p ε t z.1 z.2) ≤
          C * (ε * R⁻¹ ^ 2) := by
  let F (i : Ioi (0 : ℝ) × ℝ) := truncated p i.1 i.2 - free p i.1
  let d (i : Ioi (0 : ℝ) × ℝ) := (i.1 : ℝ) * i.2⁻¹ ^ 2
  have hw (I) :
      Envelope (fun i t x v => d i * W (p - 2) t x v) (fun i => word I (F i)) := by
    obtain ⟨C, hC, hb⟩ := Initial.truncated_word_error hp I
    refine ⟨C, hC, fun i t _ x v => ?_⟩
    rw [← mul_assoc]
    exact hb _ i.1.property i.2 t x v
  have hs : PhaseSmooth F := fun _ t _ =>
    (truncated_phase_smooth _ _ _ t).sub (free_phase_smooth _ _ t)
  obtain ⟨C, hC, hb⟩ := sobolev_of_words (show 3 < p - 2 by linarith) ha
    (fun i => mul_nonneg i.1.property.le (sq_nonneg i.2⁻¹)) hs hw
  exact ⟨C, hC, fun ε he R => hb (⟨ε, he⟩, R)⟩

/-- The approximation in every phase Sobolev norm is uniform on the slab. -/
theorem truncated_sobolev_tendsto (hp : 5 < p) (he : 0 < ε) (ha : 0 ≤ a) :
    TendstoUniformlyOn
      (fun R t => phaseNorm a (fun z => truncated p ε R t z.1 z.2 - free p ε t z.1 z.2))
      (fun _ => 0) atTop (Icc (0 : ℝ) 2) := by
  obtain ⟨C, _, hb⟩ := truncated_sobolev_error hp ha
  have h : Tendsto (fun R : ℝ => C * (ε * R⁻¹ ^ 2)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul ε).const_mul C
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [h.eventually_lt_const hδ] with R hR t ht
  rw [dist_zero_left, phaseNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (hb ε he R t ht).2.trans_lt hR

end Boltzmann
