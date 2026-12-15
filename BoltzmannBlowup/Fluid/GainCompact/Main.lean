module

public import BoltzmannBlowup.Fluid.GainCompact.Pairing
public import BoltzmannBlowup.Fluid.GainCompact.Bilinear

/-!
# Uniform compactness of the Maxwell gain in velocity

For Remark 4 after `sec:conclude`, the L¹ gap of two bounded
compactly supported gains is small as soon as finitely many
velocity averages of the inputs are close. Both the tests and the
required accuracy depend only on the prescribed L¹ error and the
common bounds for the inputs. This is the form suited to applying
velocity averaging on space-time boxes.
The main declarations are `finite_tests` and `finite_control`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

variable {A B R η : ℝ} {k f g : Vel → ℝ}

private theorem comparison {u v : Vel → ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0)
    (hg : ∀ x, R < ‖x‖ → g x = 0)
    (hu : Integrable (fun x => |u x - f x|)) (hv : Integrable (fun x => |v x - g x|))
    (he : ∀ x, ‖x‖ ≤ R → |u x - v x| ≤ A) :
    (∫ x, |f x - g x|) ≤ (∫ x, |u x - f x|) + (∫ x, |v x - g x|) + size R * A := by
  let D := (closedBall (0 : Vel) R).indicator (fun _ => A)
  have hi : Integrable D := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hu.add hv).add hi) (ae_of_all _ fun x => ?_)).trans_eq ?_
  · simp only [Pi.add_apply, D, Set.indicator, mem_closedBall, dist_zero_right]
    by_cases hx : ‖x‖ ≤ R
    · rw [ite_eq_left hx]
      have h₁ := abs_sub_le (f x) (u x) (g x)
      rw [abs_sub_comm (f x) (u x)] at h₁
      linarith only [h₁,abs_sub_le (u x) (v x) (g x), he x hx]
    · simp only [hf _ (lt_of_not_ge hx), hg _ (lt_of_not_ge hx), ite_eq_right hx, sub_zero,
        abs_zero]
      positivity
  · rw [integral_add' (hu.add hv) hi, integral_add' hu hv]
    unfold D
    rw [integral_indicator measurableSet_closedBall, setIntegral_const,
      smul_eq_mul]
    rfl

/-- Finite weak tests imply small L¹ distance of the gains, for signed
bounded inputs satisfying a common support bound. -/
theorem finite_tests_signed (hB : 0 < B) (hR : 0 < R) (hη : 0 < η) :
    ∃ (S : Finset (Vel → ℝ)) (δ : ℝ), 0 < δ ∧ (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ f g : Vel → ℝ, Confined B R f → Confined B R g →
        (∀ ψ ∈ S, |(∫ v, f v * ψ v) - ∫ v, g v * ψ v| ≤ δ) →
        (∫ v, |Qplus f f v - Qplus g g v|) ≤ η := by
  have he : 0 < η / 3 := by positivity
  obtain ⟨k,A,hc,hi,hb,hs⟩ := smoother B R he
  let L := size R * (B + B)
  let M := size (2 * R) * L * (L + 1)
  have hv := size_nonneg R
  have hw := size_nonneg (2 * R)
  have hL : 0 ≤ L := by unfold L; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := η / 3 / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hl : size (2 * R) * (L * (L * δ + δ)) ≤ η / 3 := by
    calc
      _ = M * δ := by unfold M; ring
      _ ≤ (M + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = η / 3 := by unfold δ; field_simp
  obtain ⟨S,hS,hk⟩ := smooth_comparison hc hb hR hδ B
  refine ⟨S,δ,hδ,hS,fun f g hf hg ht => ?_⟩
  have hfi := integrable_gain hf.int hf.int
  have hgi := integrable_gain hg.int hg.int
  refine (comparison hf.gain_outside hg.gain_outside
    ((smooth_int hfi hi).sub hfi).abs ((smooth_int hgi hi).sub hgi).abs
    (hk f g hf hg ht)).trans ?_
  linarith only [hs f hf,hs g hg,hl]

/-- For nonnegative inputs supported in the ball of radius `R` and
bounded by `B`, finitely many compactly supported continuous tests
suffice to control the gain in velocity L¹. -/
theorem finite_tests (hB : 0 < B) (hR : 0 < R) (hη : 0 < η) :
    ∃ (S : Finset (Vel → ℝ)) (δ : ℝ), 0 < δ ∧ (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ f g : Vel → ℝ, Measurable f → Measurable g → (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) →
        (∀ v, f v ≤ B) → (∀ v, g v ≤ B) → (∀ v, R < ‖v‖ → f v = 0) →
        (∀ v, R < ‖v‖ → g v = 0) →
        (∀ ψ ∈ S, |(∫ v, f v * ψ v) - ∫ v, g v * ψ v| ≤ δ) →
        (∫ v, |Qplus f f v - Qplus g g v|) ≤ η := by
  obtain ⟨S,δ,hδ,hS,ht⟩ := finite_tests_signed hB hR hη
  exact ⟨S,δ,hδ,hS,fun f g mf mg pf pg bf bg sf sg =>
    ht f g ⟨mf,fun v => (abs_of_nonneg (pf v)).trans_le (bf v),sf⟩
      ⟨mg,fun v => (abs_of_nonneg (pg v)).trans_le (bg v),sg⟩⟩

/-- Additive estimate for integration in space-time. There is a fixed
finite set of tests whose total error controls the gain up to the
prescribed tolerance. -/
theorem finite_control (hB : 0 < B) (hR : 0 < R) (hη : 0 < η) :
    ∃ (S : Finset (Vel → ℝ)) (C : ℝ), 0 ≤ C ∧ (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ f g : Vel → ℝ, Confined B R f → Confined B R g →
        (∫ v, |Qplus f f v - Qplus g g v|) ≤
          η + C * ∑ ψ ∈ S, |(∫ v, f v * ψ v) - ∫ v, g v * ψ v| := by
  obtain ⟨S,δ,hδ,hS,ht⟩ := finite_tests_signed hB hR hη
  let L := size R * B
  let C := (2 * L * (2 * L)) / δ
  have hv := size_nonneg R
  have hL : 0 ≤ L := by unfold L; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨S,C,hC,hS,fun f g hf hg => ?_⟩
  let d (ψ : Vel → ℝ) := |(∫ v, f v * ψ v) - ∫ v, g v * ψ v|
  have hd (ψ : Vel → ℝ) : 0 ≤ d ψ := abs_nonneg _
  by_cases hs : ∀ ψ ∈ S, d ψ ≤ δ
  · exact (ht f g hf hg hs).trans
      (le_add_of_nonneg_right (mul_nonneg hC (Finset.sum_nonneg fun ψ _ => hd ψ)))
  push Not at hs
  obtain ⟨ψ,hψ,hbig⟩ := hs
  have hsum : δ ≤ ∑ ψ ∈ S, d ψ :=
    hbig.le.trans (Finset.single_le_sum (fun ψ _ => hd ψ) hψ)
  have hmass : (∫ v, |f v - g v|) ≤ 2 * L := by
    refine (hf.sub hg).mass_le.trans_eq ?_
    unfold L
    ring
  refine (gain_lipschitz_of_mass hf.int hg.int hf.mass_le hg.mass_le).trans ?_
  calc
    _ ≤ 2 * L * (2 * L) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = C * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ C * ∑ ψ ∈ S, d ψ := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ _ := le_add_of_nonneg_left hη.le

end BoltzmannBlowup.Fluid.GainCompact
