module

public import BoltzmannBlowup.Phase.Square
public import BoltzmannBlowup.Phase.Uniform
public import BoltzmannBlowup.Phase.Linearity
public import BoltzmannBlowup.Phase.Difference
public import BoltzmannBlowup.Regularity.Difference

/-!
# From uniform difference estimates to Sobolev continuity

For §2.5 of Theorem 1 (`theo:main`), it suffices to control the
zeroth and one higher integer difference of the collision remainder.
The same estimates apply to time increments. Their constants tend
to zero by dominated convergence, uniformly over scales and directions.
The Fourier estimate then gives continuity at the fractional exponent.

Main declarations `SquareBound.sobolev`, `SquareBound.increment` and
`phase_continuous_of_differences`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Regular

variable {F : Field} {S : Set ℝ} {s t : ℝ} {j : ℕ}

/-- At order zero the majorant directly bounds the squared phase norm. -/
theorem SquareBound.integrable_sq (hb : SquareBound F S 0) (ht : t ∈ S)
    (hm : Measurable (F t)) :
    Integrable (fun z => ‖F t z‖ ^ 2) (volume.prod volume) := by
  obtain ⟨G, hi, _, h⟩ := hb
  refine hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  simpa [diff] using h t ht 0 (by simp) 1 one_pos le_rfl z

/-- Each slice belongs to the indicated Sobolev space. -/
theorem SquareBound.sobolev (hb : SquareBound F S j) (h₀ : SquareBound F S 0)
    (hs : 0 ≤ s) (hsj : s ≤ j) (ht : t ∈ S)
    (hm : Measurable (F t)) (hi : Integrable (F t) (volume.prod volume)) :
    IntegrablePhaseSobolev s (F t) := by
  obtain ⟨G, hG, hp, h⟩ := hb
  obtain ⟨_, _, bound⟩ := phase_difference_bound j s hs hsj
  refine (bound (F t) (∫ z, G z ∂volume.prod volume) hm hi
    (h₀.integrable_sq ht hm) (integral_nonneg hp) ?_).1
  intro e he a ha ha'
  rw [← integral_mul_const]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hG.mul_const _) (Eventually.of_forall (h t ht e he a ha ha'))

/-- Uniform smallness of the difference estimates for a time increment. -/
theorem SquareBound.increment (hb : SquareBound F S j) (ht : t ∈ S)
    (hsm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (hc : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2) (S ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[S] t, ∀ e : Phase, ‖e‖ ≤ 1 → ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∫ z, |diff (F u - F t) (List.replicate j (a • e)) z| ^ 2 ∂volume.prod volume) ≤
      ε * a ^ (2 * j) := by
  obtain ⟨G, hG, _, h⟩ := hb
  refine uniform_diff_integral ht hsm hc (hG.const_mul 4) ?_ ε hε
  intro u hu e he a ha ha' z
  change |diff (fun w => F u w - F t w) _ z| ^ 2 ≤ 4 * G z * _
  rw [diff_sub, sq_abs]
  have h₁ := h u hu e he a ha ha' z
  have h₂ := h t ht e he a ha ha' z
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁, h₂, sq_nonneg (diff (F u) (List.replicate j (a • e)) z +
    diff (F t) (List.replicate j (a • e)) z)]

/-- An integrable family of smooth phase profiles with a common squared
difference bound through order `j` is continuous in every H^s, 0 ≤ s ≤ j,
provided the phase derivatives are jointly continuous. -/
theorem phase_continuous_of_differences (hs : 0 ≤ s) (hsj : s ≤ j)
    (hi : ∀ u ∈ S, Integrable (F u) (volume.prod volume))
    (hsm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (hc : ∀ i : ℕ, ContinuousOn
      (fun p : ℝ × Phase => iteratedFDeriv ℝ i (F p.1) p.2) (S ×ˢ univ))
    (h₀ : SquareBound F S 0) (hb : SquareBound F S j) : PhaseContinuousOn s F S := by
  have hm (u) (hu : u ∈ S) := (hsm u hu).continuous.measurable
  have hS (u) (hu : u ∈ S) := hb.sobolev h₀ hs hsj hu (hm u hu) (hi u hu)
  refine ⟨hS, ?_⟩
  intro t ht
  obtain ⟨C, hC, bound⟩ := phase_difference_bound j s hs hsj
  apply tendsto_order.2
  constructor
  · intro b hb'
    exact Eventually.of_forall fun _ =>
      hb'.trans_le (integral_nonneg fun p => mul_nonneg (phaseWeight_nonneg s p) (sq_nonneg _))
  intro ε hε
  let η := ε / (4 * (C + 1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : C * (η + η) < ε := by
    have h : η * (4 * (C + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [h, hη, hε]
  filter_upwards [eventually_mem_nhdsWithin, h₀.increment ht hsm (hc 0) hη,
    hb.increment ht hsm (hc j) hη] with u hu hsmall hhigh
  have hL := (hS u hu).2.1.sub (hS t ht).2.1
  have hlow : (∫ z, ‖(F u - F t) z‖ ^ 2 ∂volume.prod volume) ≤ η := by
    simpa [diff, Real.norm_eq_abs] using hsmall 0 (by simp) 1 one_pos le_rfl
  have h := (bound (F u - F t) η ((hm u hu).sub (hm t ht))
    ((hi u hu).sub (hi t ht)) ((memLp_two_iff_integrable_sq_norm
      hL.aestronglyMeasurable).mp hL) hη.le hhigh).2
  refine lt_of_le_of_lt ?_ hη'
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlow) hC))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with p
  change phaseWeight s p * ‖realPhaseFourier (F u) p - realPhaseFourier (F t) p‖ ^ 2 =
    phaseWeight s p * ‖realPhaseFourier (F u - F t) p‖ ^ 2
  rw [realPhaseFourier_sub (hm u hu) (hm t ht) (hi u hu) (hi t ht)]

end BoltzmannBlowup.Regular
