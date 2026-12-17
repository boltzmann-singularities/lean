module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The density after a shift and dilation of a uniform shell

In the proof of `eq:shift` (2.3) in §2.1, the image of the shell
under u ↦ v − λu has a uniform density on a translated shell.
Theorems `shellDensity_formula`, `shellDensity_le` and
`shellDensity_support` give its exact value, bound and support.
The proof uses the finite dimension n as a parameter. This includes
both n = 3 in §2.1 and n = 2 in Remark 4 (Dimension two).
The lemma `bracket_comparison` also treats both dimensions at once
for small relative speeds in the proof of `eq:line` (2.1).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric Function

namespace BoltzmannSoft.Scales

variable {E : Type*} [NormedAddCommGroup E]

/-- If the four velocities differ from v by at most one, the bracket
at v and at any of them differ by a factor of at most two. The identity
for the sum of squared displacements follows from the collision geometry. -/
theorem bracket_comparison {V : E → ℝ} (h₁ : ∀ y, 1 ≤ V y)
    (hV : ∀ y z, V y ≤ V (y - z) + ‖z‖) {v w y z : E}
    (hs : ‖v - y‖ ^ 2 + ‖v - z‖ ^ 2 = ‖v - w‖ ^ 2) (hr : ‖v - w‖ ≤ 1) :
    ∀ u ∈ ({v, w, y, z} : Set E), V v / 2 ≤ V u ∧ V u ≤ 2 * V v := by
  intro u hu
  have hu' : ‖v - u‖ ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hr 2
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · simp
    · exact hr
    · nlinarith only [h, hs, sq_nonneg ‖v - z‖]
    · nlinarith only [h, hs, sq_nonneg ‖v - y‖]
  have hp := hV v (v - u)
  have hq := hV u (u - v)
  rw [sub_sub_cancel] at hp hq
  rw [norm_sub_rev] at hq
  constructor <;> linarith only [hp, hq, hu', h₁ u, h₁ v]

variable [NormedSpace ℝ E]

/-- Uniform density on a shell of radius S about v when the volume of
a shell of radius one is A. -/
def shellDensity (v : E) (S A : ℝ) : E → ℝ :=
  {y | ‖v - y‖ ∈ Ico S (2 * S)}.indicator (fun _ => (A * S ^ Module.finrank ℝ E)⁻¹)

/-- The density is bounded by the reciprocal of the shell volume. -/
theorem shellDensity_le (v y : E) {S A : ℝ} (hS : 0 < S) (hA : 0 < A) :
    shellDensity v S A y ≤ A⁻¹ * (S ^ Module.finrank ℝ E)⁻¹ := by
  unfold shellDensity
  by_cases h : ‖v - y‖ ∈ Ico S (2 * S)
  · rw [indicator_of_mem (show y ∈ {y | ‖v - y‖ ∈ Ico S (2 * S)} from h), mul_inv]
  · rw [indicator_of_notMem (show y ∉ {y | ‖v - y‖ ∈ Ico S (2 * S)} from h)]
    positivity

/-- The large-shift case of (2.3) places the density in the ball of
radius 6S about zero. -/
theorem shellDensity_support {v : E} {S : ℝ} (A : ℝ) (h : ‖v‖ ≤ 4 * S) :
    support (shellDensity v S A) ⊆ ball (0 : E) (6 * S) := by
  refine support_indicator_subset.trans ?_
  intro y hy
  rw [mem_ball, dist_zero_right]
  have hn : ‖y‖ ≤ ‖v‖ + ‖v - y‖ := by simpa using norm_sub_le v (v - y)
  linarith only [hn, h, hy.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The translated shell density is Borel measurable. -/
theorem shellDensity_measurable (v : E) (S A : ℝ) :
    Measurable (shellDensity v S A) :=
  measurable_const.indicator (measurableSet_Ico.preimage
    ((measurable_const.sub measurable_id).norm))

/-- The pushforward of the uniform shell average, expressed by integration
against arbitrary real test functions. -/
theorem shellDensity_formula (μ : Measure E) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] (v : E)
    {R c A : ℝ} (hc : 0 < c)
    (hvol : μ.real {u : E | ‖u‖ ∈ Ico R (2 * R)} = A * R ^ Module.finrank ℝ E)
    (F : E → ℝ) :
    (∫ u in {u : E | ‖u‖ ∈ Ico R (2 * R)}, F (v - c • u) ∂μ) /
      μ.real {u : E | ‖u‖ ∈ Ico R (2 * R)} =
      ∫ y, shellDensity v (c * R) A y * F y ∂μ := by
  let S := {u : E | ‖u‖ ∈ Ico R (2 * R)}
  let W := {y : E | ‖v - y‖ ∈ Ico (c * R) (2 * (c * R))}
  have hs : MeasurableSet S := measurableSet_Ico.preimage measurable_norm
  have hw (u : E) : v - c • u ∈ W ↔ u ∈ S := by
    simp only [W, S, mem_ofPred_eq, mem_Ico, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hc.le,
      mul_left_comm (2 : ℝ) c, mul_le_mul_iff_right₀ hc, mul_lt_mul_iff_right₀ hc]
  have he : S.indicator (fun u => F (v - c • u)) = fun u => W.indicator F (v - c • u) := by
    funext u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, indicator_of_mem ((hw u).mpr hu)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt (hw u).mp hu)]
  have hd : (fun y => shellDensity v (c * R) A y * F y) =
      fun y => (A * (c * R) ^ Module.finrank ℝ E)⁻¹ * W.indicator F y := by
    funext y
    by_cases hy : y ∈ W
    · rw [shellDensity, indicator_of_mem hy, indicator_of_mem hy]
    · rw [shellDensity, indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, mul_zero]
  rw [← integral_indicator hs, he, Measure.integral_comp_smul_of_nonneg μ
    (fun u => W.indicator F (v - u)) c (hR := hc.le),
    integral_sub_left_eq_self (W.indicator F) μ v, smul_eq_mul, hvol, hd,
    integral_const_mul, mul_pow, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  ring

end BoltzmannSoft.Scales
