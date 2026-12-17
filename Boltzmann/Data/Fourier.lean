module

public import Boltzmann.Data.Moments
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative phase Fourier decay

For the Sobolev assertions in Theorem 1 (`theo:main` (ii)) and the final
corollary, we use the L¹ bounds on the full phase derivatives in `eq:approx`
(1.3). This gives explicit pointwise polynomial Fourier decay and avoids having to
choose an interpolation theorem at fractional orders. The six-dimensional pairing
is written on the ordinary product normed space. Fubini identifies its Fourier
integral with `phaseTransform`.

The main results are `phaseTransform_eq_fourierIntegral`,
`continuous_phaseTransform` and `pow_mul_phaseTransform_le`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Topology Real VectorFourier
open scoped RealInnerProductSpace FourierTransform ContDiff

/-- Euclidean duality pairing on the two copies of phase space. -/
def phasePair : (Vel × Vel) →L[ℝ] (Vel × Vel) →L[ℝ] ℝ :=
  let X := ContinuousLinearMap.fst ℝ Vel Vel
  let V := ContinuousLinearMap.snd ℝ Vel Vel
  (innerSL ℝ (E := Vel)).bilinearComp X X + (innerSL ℝ (E := Vel)).bilinearComp V V

/-- The duality pairing evaluated on a position-velocity pair and its dual. -/
theorem phasePair_apply (z w : Vel × Vel) :
    phasePair z w = ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ := rfl

/-- The pairing dominates the square of the product norm. -/
theorem norm_sq_le_phasePair (w : Vel × Vel) : ‖w‖ ^ 2 ≤ phasePair w w := by
  rw [phasePair_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Prod.norm_def]
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The two successive Fourier integrals are a single integral against
the character of the six-dimensional pairing. -/
theorem phaseTransform_eq_fourierIntegral {g : Vel × Vel → ℝ} (hg : Integrable g) :
    phaseTransform g = fourierIntegral fourierChar volume phasePair.toLinearMap₁₂
      (Complex.ofRealLI ∘ g) := by
  funext w
  have hgc : Integrable (Complex.ofRealLI ∘ g) := hg.ofReal
  have hi : Integrable (fun z : Vel × Vel => fourierChar (-phasePair z w) • (g z : ℂ))
      (volume.prod volume) := (Real.fourierIntegral_convergent_iff' phasePair w).mpr hgc
  change phaseTransform g w = ∫ z : Vel × Vel, fourierChar (-phasePair z w) • (g z : ℂ)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hi]
  simp only [phaseTransform, Real.fourier_eq, phasePair_apply, neg_add, AddChar.map_add_eq_mul,
    mul_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  simp only [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

/-- For each integrable profile the transform is continuous in both frequencies. -/
theorem continuous_phaseTransform {g : Vel × Vel → ℝ} (hg : Integrable g) :
    Continuous (phaseTransform g) := by
  rw [phaseTransform_eq_fourierIntegral hg]
  exact VectorFourier.fourierIntegral_continuous continuous_fourierChar phasePair.continuous₂
    hg.ofReal

/-- The transform is bounded by the L¹ norm. -/
theorem norm_phaseTransform_le {g : Vel × Vel → ℝ} (hg : Integrable g) (w : Vel × Vel) :
    ‖phaseTransform g w‖ ≤ ∫ z, |g z| := by
  rw [phaseTransform_eq_fourierIntegral hg]
  refine (norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq ?_
  simp only [Function.comp_apply, LinearIsometry.norm_map, Real.norm_eq_abs]


private theorem phase_derivative_lower (g : Vel × Vel → ℂ) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ j : ℕ, Integrable (iteratedFDeriv ℝ j g)) (n : ℕ) (w : Vel × Vel) :
    ‖w‖ ^ n * ‖fourierIntegral fourierChar volume phasePair.toLinearMap₁₂ g w‖ ≤
      ∫ z, ‖iteratedFDeriv ℝ n g z‖ := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Vel × Vel)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let T := fourierIntegral fourierChar volume phasePair.toLinearMap₁₂ g
  let D := fourierIntegral fourierChar volume phasePair.toLinearMap₁₂ (iteratedFDeriv ℝ n g)
  have hdn := norm_fourierIntegral_le_integral_norm fourierChar volume
    phasePair.toLinearMap₁₂ (iteratedFDeriv ℝ n g) w
  have he : ‖D w (fun _ => w)‖ = (2 * π) ^ n * (|phasePair w w| ^ n * ‖T w‖) := by
    unfold D T
    rw [fourierIntegral_iteratedFDeriv phasePair (N := ⊤) hg (fun j _ => hi j)
      (show (n : ℕ∞) ≤ ⊤ from le_top)]
    simp
  have hle := (D w).le_opNorm (fun _ => w)
  rw [he] at hle
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  have hnn : 0 ≤ ∫ z, ‖iteratedFDeriv ℝ n g z‖ := integral_nonneg fun _ => norm_nonneg _
  by_cases hw : ‖w‖ ^ n = 0
  · rw [hw, zero_mul]
    exact hnn
  have hp := lt_of_le_of_ne (pow_nonneg (norm_nonneg w) n) (Ne.symm hw)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (‖w‖ ^ 2) ^ n * ‖T w‖ := by rw [sq, mul_pow]; unfold T; ring
    _ ≤ |phasePair w w| ^ n * ‖T w‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) ((norm_sq_le_phasePair w).trans (le_abs_self _)) n)
      (norm_nonneg _)
    _ ≤ (2 * π) ^ n * (|phasePair w w| ^ n * ‖T w‖) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [one_le_pi_div_two]))
    _ ≤ ‖D w‖ * ‖w‖ ^ n := hle
    _ ≤ _ := mul_le_mul_of_nonneg_right hdn hp.le

/-- Integration by parts gives the nth frequency power at a cost of a
single full Fréchet derivative of order n in L¹. -/
theorem pow_mul_phaseTransform_le {g : Vel × Vel → ℝ} (hg : ContDiff ℝ ∞ g)
    (hI : Integrable g) (hi : ∀ j : ℕ, Integrable (fun z => ‖iteratedFDeriv ℝ j g z‖))
    (n : ℕ) (w : Vel × Vel) :
    ‖w‖ ^ n * ‖phaseTransform g w‖ ≤ ∫ z, ‖iteratedFDeriv ℝ n g z‖ := by
  let G := Complex.ofRealLI ∘ g
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have he (j : ℕ) (z : Vel × Vel) : ‖iteratedFDeriv ℝ j G z‖ = ‖iteratedFDeriv ℝ j g z‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp)
  have hgi (j : ℕ) : Integrable (iteratedFDeriv ℝ j G) := by
    apply (integrable_norm_iff
      (hG.continuous_iteratedFDeriv (m := j) (by simp)).aestronglyMeasurable).mp
    simpa only [he] using hi j
  rw [phaseTransform_eq_fourierIntegral hI]
  exact (phase_derivative_lower G hG hgi n w).trans_eq
    (integral_congr_ae (Eventually.of_forall fun z => he n z))

end Boltzmann
