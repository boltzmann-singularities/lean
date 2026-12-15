module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Tests
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# A continuous phase correlation and its Fubini formulas

To identify the weak H² graph in §2 (`sec:regular`, `eq:approx`), use
strong continuity of translations on phase L². `cross_test` allows
derivatives of the first factor to be transferred onto a test and then
paired with the second factor in the other order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- The correlation of two entries in the weak derivative graph. -/
def cross (F G : Lp ℝ 2 phaseVolume) (y : Phase) :=
  ∫ z, F z * G (z+y) ∂phaseVolume

variable (F G : Lp ℝ 2 phaseVolume)

/-- Continuity follows from the strong continuity of translations in L². -/
theorem cross_continuous : Continuous (cross F G) := by
  let σ : Phase → C(Phase, Phase) := fun y => ⟨fun z => z+y,by fun_prop⟩
  have hc : Continuous σ :=
    ContinuousMap.continuous_of_continuous_uncurry _ (show Continuous (fun p : Phase × Phase =>
      p.2 + p.1) by fun_prop)
  have hm (y : Phase) : MeasurePreserving (σ y) phaseVolume phaseVolume :=
    measurePreserving_add_right phaseVolume y
  have ht := (show Continuous (fun _ : Phase => G) from continuous_const).compMeasurePreservingLp
    hc hm (by norm_num)
  apply ((show Continuous (fun _ : Phase => F) from continuous_const).inner (𝕜 := ℝ) ht).congr
  intro y
  rw [L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_compMeasurePreserving G (hm y)).mono fun z hz => by
    simp only [Real.inner_apply,hz]; rfl)

/-- Canonical phase L² representatives satisfy the square bound given by
their squared norm. -/
theorem phase_bound (u : Lp ℝ 2 phaseVolume) : SquareBound phaseVolume u (‖u‖^2) := by
  have he := LerayEntropy.norm_square (Lp.memLp u)
  simp only [Lp.toLp_coeFn] at he
  exact ⟨(Lp.stronglyMeasurable u).measurable,(Lp.memLp u).integrable_sq,he.ge⟩

/-- An absolute bound uniform in the translation. -/
theorem cross_bound (y : Phase) : ‖cross F G y‖ ≤ ‖F‖^2 + ‖G‖^2 :=
  (norm_integral_le_integral_norm _).trans ((phase_bound F).integral_norm_mul
    ((phase_bound G).comp (measurePreserving_add_right phaseVolume y)))

private theorem shear_preserving : MeasurePreserving (fun w : Phase × Phase => (w.1,w.1+w.2))
      (phaseVolume.prod phaseVolume) (phaseVolume.prod phaseVolume) :=
    (MeasurePreserving.id phaseVolume).skew_product (g := fun z y => z+y)
      (by unfold Function.uncurry; fun_prop) (.of_forall fun z =>
        (measurePreserving_add_left phaseVolume z).map_eq)

private theorem mixed_measurable {p : Phase → ℝ} (hp : Probe p) :
    Measurable (fun w : Phase × Phase => F w.1 * (p (w.2-w.1) * G w.2)) :=
    ((Lp.stronglyMeasurable F).measurable.comp measurable_fst).mul
      ((hp.smooth.continuous.measurable.comp (measurable_snd.sub measurable_fst)).mul
        ((Lp.stronglyMeasurable G).measurable.comp measurable_snd))

private theorem mixed_integrable {p : Phase → ℝ} (hp : Probe p) :
    Integrable (fun w : Phase × Phase => F w.1 * (p (w.2-w.1) * G w.2))
      (phaseVolume.prod phaseVolume) := by
  have hf := mixed_measurable F G hp
  apply (shear_preserving.integrable_comp hf.aestronglyMeasurable).mp
  apply (integrable_prod_iff' (hf.comp shear_preserving.measurable).aestronglyMeasurable).mpr
  have hb y := (phase_bound G).comp (measurePreserving_add_right phaseVolume y)
  have hi : Integrable p phaseVolume := hp.smooth.continuous.integrable_of_hasCompactSupport
    hp.compact
  constructor
  · refine ae_of_all _ fun y => ?_
    simpa only [Function.comp_def,add_sub_cancel_left,mul_left_comm _ (p _)] using
      (((phase_bound F).mul (hb y)).const_mul (p y))
  · apply (hi.norm.mul_const (‖F‖^2 + ‖G‖^2)).mono'
      ((hf.comp shear_preserving.measurable).stronglyMeasurable.norm.integral_prod_left'
        |>.aestronglyMeasurable)
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.comp_def,add_sub_cancel_left,mul_left_comm _ (p _),norm_mul,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [norm_mul] using (phase_bound F).integral_norm_mul (hb y))
      (norm_nonneg _)

/-- Test a correlation and change the order of integration. Both expressions
admit all derivatives of a smooth compactly supported test. -/
theorem cross_test {p : Phase → ℝ} (hp : Probe p) :
    (∫ y, cross F G y * p y ∂phaseVolume) =
      (∫ y, G y * (∫ z, F z * p (y-z) ∂phaseVolume) ∂phaseVolume) ∧
    (∫ y, G y * (∫ z, F z * p (y-z) ∂phaseVolume) ∂phaseVolume) =
      (∫ z, F z * (∫ y, p (y-z) * G y ∂phaseVolume) ∂phaseVolume) ∧
    Integrable (fun z => F z * (∫ y, p (y-z) * G y ∂phaseVolume)) phaseVolume := by
  have hi := mixed_integrable F G hp
  let K : Phase × Phase → ℝ := fun w => F w.1 * (p (w.2-w.1) * G w.2)
  have hk : Measurable K := mixed_measurable F G hp
  have hK : Integrable K (phaseVolume.prod phaseVolume) := hi
  have he : (∫ w, K w ∂phaseVolume.prod phaseVolume) =
      ∫ y, G y * (∫ z, F z * p (y-z) ∂phaseVolume) ∂phaseVolume := by
    rw [integral_prod_symm _ hK]
    simp_rw [K,← mul_assoc,integral_mul_const,mul_comm _ (G _)]
  refine ⟨?_,?_,?_⟩
  · have hi' : Integrable (fun z : Phase × Phase => K (z.1,z.1+z.2))
        (phaseVolume.prod phaseVolume) :=
      (shear_preserving.integrable_comp hk.aestronglyMeasurable).mpr hK
    rw [← he,← preserved_integral shear_preserving hk,integral_prod_symm _ hi']
    simp only [K,cross,add_sub_cancel_left,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun z => ?_))
    ring
  · rw [← he,integral_prod _ hK]
    simp only [K,integral_const_mul]
  · simpa only [integral_const_mul] using hi.integral_prod_left

end BoltzmannBlowup.Fluid.H2
