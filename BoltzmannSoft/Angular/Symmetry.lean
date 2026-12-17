module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Symmetrisation and absolute integrability

Section 1.1, `eq:be` (1.1), and Remark 4 on dimension two. The bounded
ratio in `integrable_of_even` recovers the raw integral from the one
with even angular weight. The substitution in `integral_average` then
shows that taking the even part preserves both absolute integrability
and the value of the integral. These arguments allow arbitrary velocity
slices and apply in both dimensions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft.AngularSymmetry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem raw_ratio (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ‖a / ((a + c) / 2)‖ ≤ 2 ∧ a / ((a + c) / 2) * ((a + c) / 2) = a := by
  have h : a ≤ 2 * ((a + c) / 2) := by linarith only [hc]
  rcases (show 0 ≤ (a + c) / 2 by positivity).eq_or_lt with he | he
  · have hz : a = 0 := by linarith only [ha, h, he]
    simp [hz]
  · rw [Real.norm_of_nonneg (div_nonneg ha he.le)]
    exact ⟨(div_le_iff₀ he).mpr h, div_mul_cancel₀ _ he.ne'⟩

/-- The raw angular factor is a bounded measurable multiple of its even
part. Neither the remaining factors nor their signs are restricted. -/
theorem integrable_of_even {b : ℝ → ℝ} (hb : Measurable b) (hn : ∀ x, 0 ≤ b x)
    {θ : X → ℝ} (hθ : Measurable θ) (A F : X → ℝ)
    (hi : Integrable (fun z => A z * ((b (θ z) + b (-θ z)) / 2) * F z) μ) :
    Integrable (fun z => A z * b (θ z) * F z) μ := by
  have hm : Measurable (fun z => b (θ z) / ((b (θ z) + b (-θ z)) / 2)) :=
    (hb.comp hθ).div (((hb.comp hθ).add (hb.comp hθ.neg)).div_const _)
  have h := hi.bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun z => (raw_ratio _ _ (hn (θ z)) (hn (-θ z))).1)
  refine h.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← mul_assoc, mul_left_comm _ (A z), (raw_ratio _ _ (hn (θ z)) (hn (-θ z))).2]

/-- If reversing the scattering direction averages two copies of the
same integrand, a measure-preserving substitution recovers its integral. -/
theorem integral_average {flip : X ≃ᵐ X} (hp : MeasurePreserving flip μ μ)
    {raw even : X → ℝ} (he : ∀ z, even z = (raw z + raw (flip z)) / 2)
    (hr : Integrable even μ → Integrable raw μ) :
    (Integrable raw μ ↔ Integrable even μ) ∧
      (∫ z, raw z ∂μ) = ∫ z, even z ∂μ := by
  refine ⟨⟨fun hi => ?_, hr⟩, ?_⟩
  · have hj := hp.integrable_comp_of_integrable hi
    exact ((hi.add hj).div_const 2).congr (Eventually.of_forall fun z => (he z).symm)
  · by_cases hi : Integrable raw μ
    · have hj := hp.integrable_comp_of_integrable hi
      unfold Function.comp at hj
      simp_rw [he]
      rw [integral_div, integral_add hi hj, hp.integral_comp']
      ring
    · rw [integral_undef hi, integral_undef (mt hr hi)]

end BoltzmannSoft.AngularSymmetry
