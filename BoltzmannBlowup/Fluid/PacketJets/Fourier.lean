module

public import BoltzmannBlowup.Fluid.PacketJets.Generator
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform derivative bound from pure directions

For the subpower constants after (3.3), `eq:net`, it is useful to
derive mixed estimates using only the separate bounds in a packet.
In this auxiliary interpolation lemma we choose, for each frequency,
a direction with a large projection. Integration by parts along that
direction controls the full derivative by Fourier inversion. The main
statement is `directional_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real RealInnerProductSpace ContDiff FourierTransform

namespace BoltzmannBlowup.Fluid.PacketJets

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f : E → ℂ}

private theorem integrable_derivative (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (iteratedFDeriv ℝ n f) :=
  (hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hc.iteratedFDeriv n)

/-- One pure derivative suffices for a Fourier bound in every
frequency with a sufficiently large projection on its direction. -/
theorem frequency_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {ξ w : E} (hw : ‖ξ‖ ≤ 2 * |⟪ξ,w⟫|) (n : ℕ) :
    ‖ξ‖ ^ n * ‖𝓕 f ξ‖ ≤ ∫ x, ‖iteratedFDeriv ℝ n f x (fun _ => w)‖ := by
  have he := Real.fourier_continuousMultilinearMap_apply (v := ξ)
    (m := fun _ => w) (integrable_derivative hf hc n)
  rw [Real.fourier_iteratedFDeriv (N := ⊤) hf (fun i _ => integrable_derivative hf hc i) le_top,
    VectorFourier.fourierPowSMulRight_apply] at he
  refine le_trans ?_ (Real.norm_fourier_le_integral_norm
    (fun x => iteratedFDeriv ℝ n f x (fun _ => w)) ξ)
  rw [← he]
  simp only [neg_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    norm_smul,norm_pow,norm_neg,norm_mul,Complex.norm_real,Complex.norm_I,
    Real.norm_of_nonneg Real.pi_pos.le,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num,
    Real.norm_eq_abs]
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact hw.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _))

private theorem majorant (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (m d : ℕ) (B : ℝ)
    (h : ∀ ξ : E, ∃ w : E, ‖ξ‖ ≤ 2 * |⟪ξ,w⟫| ∧ ∀ j ≤ m+d,
      (∫ x, ‖iteratedFDeriv ℝ j f x (fun _ => w)‖) ≤ B) (ξ : E) :
    ‖𝓕 (iteratedFDeriv ℝ m f) ξ‖ ≤
      ((2 * π) ^ m * 2 ^ (d-1) * 2) * B * (1+‖ξ‖)^(-(d:ℝ)) := by
  obtain ⟨w,hw,hb⟩ := h ξ
  have h₁ := (frequency_bound hf hc hw m).trans (hb m (by omega))
  have h₂ := (frequency_bound hf hc hw (m+d)).trans (hb _ le_rfl)
  rw [Real.fourier_iteratedFDeriv (N := ⊤) hf (fun i _ => integrable_derivative hf hc i) le_top]
  refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),norm_neg (innerSL ℝ (E := E))]
  have hh : (1+‖ξ‖)^d * (‖ξ‖^m * ‖𝓕 f ξ‖) ≤ 2^(d-1) * (2*B) := by
    refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg ξ) d)
      (by positivity : 0 ≤ ‖ξ‖^m * ‖𝓕 f ξ‖)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [one_pow,one_add_mul,← mul_assoc (‖ξ‖^d),← pow_add,Nat.add_comm d,two_mul]
    exact add_le_add h₁ h₂
  calc
    _ ≤ (2*π)^m * ‖ξ‖^m * ‖𝓕 f ξ‖ * (1+‖ξ‖)^d := by
      gcongr ?_ ^ m * _ * _ * _
      exact mul_le_of_le_one_right (by positivity) (norm_innerSL_le ℝ)
    _ = (2*π)^m * ((1+‖ξ‖)^d * (‖ξ‖^m * ‖𝓕 f ξ‖)) := by ring
    _ ≤ (2*π)^m * (2^(d-1) * (2*B)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Uniform interpolation from pure directional derivatives in a
spanning collection. The direction may depend on the frequency.
Only finitely many orders higher than the target are used. -/
theorem directional_bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ f : E → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ B : ℝ, 0 ≤ B → (∀ ξ : E, ∃ w : E, ‖ξ‖ ≤ 2 * |⟪ξ,w⟫| ∧
        ∀ j ≤ m+(Module.finrank ℝ E+1),
          (∫ x, ‖iteratedFDeriv ℝ j f x (fun _ => w)‖) ≤ B) →
      ‖iteratedFDeriv ℝ m f 0‖ ≤ C * B := by
  let d := Module.finrank ℝ E + 1
  let a := (2*π)^m * 2^(d-1) * 2
  let g := fun ξ : E => (1+‖ξ‖)^(-(d:ℝ))
  have hg : Integrable g :=
    integrable_one_add_norm (r := (d:ℝ)) (by unfold d; norm_num)
  refine ⟨max 1 (a * ∫ ξ, g ξ),zero_lt_one.trans_le (le_max_left _ _),
    fun f hf hc B hB h => ?_⟩
  let F := iteratedFDeriv ℝ m f
  have hF : Integrable F := integrable_derivative hf hc m
  have hC : Continuous F := hf.continuous_iteratedFDeriv (by simp)
  have ht : Continuous (𝓕 F) := by
    apply (Real.contDiff_fourier (N := 0) (f := F) ?_).continuous
    intro n hn
    have : n = 0 := by exact_mod_cast le_antisymm hn (by simp)
    simpa only [this,pow_zero,one_mul] using hF.norm
  have hm : ∀ ξ, ‖𝓕 F ξ‖ ≤ a*B*g ξ := majorant hf hc m d B h
  have hi : Integrable (𝓕 F) := (hg.const_mul (a*B)).mono'
    ht.aestronglyMeasurable (ae_of_all _ hm)
  change ‖F 0‖ ≤ _
  rw [← hF.fourierInv_fourier_eq hi hC.continuousAt,Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  refine (integral_mono hi.norm (hg.const_mul (a*B)) hm).trans ?_
  rw [integral_const_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB

end BoltzmannBlowup.Fluid.PacketJets
