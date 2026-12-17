module

public import Boltzmann.Spherical.Kernel

/-!
# Absolute convergence on the full sphere

For §1, `eq:boltz` (1.1), `finite_iff` transfers absolute convergence of the gain
and loss between surface area and the folded polar coordinates. The argument
uses the angular change of variables for nonnegative even functions before any
finiteness assumption. `Finite.integrable` then gives integrability of the signed
collision integrand on the product space.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {b : ℝ → ℝ} {h γ : ℝ} {f : Vel → ℝ} {v : Vel}

private theorem measurable_weight (hb : Measurable b) (γ h : ℝ) (v : Vel) :
    Measurable (fun z : Vel × Direction => weight γ b h v z.1 z.2.val) := by
  unfold weight NormedSpace.normalize
  apply Measurable.mul
  · fun_prop
  exact (measurable_cut hb h).comp (by fun_prop)

private theorem weight_nonneg (hn : Nonnegative b) (γ h : ℝ) (v w σ : Vel) :
    0 ≤ weight γ b h v w σ :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (cut_nonneg hn _ _)

/-- Absolute convergence of gain and loss dominates the signed integral in (1.1). -/
theorem Finite.integrable (H : Finite γ b h f v) (hb : Measurable b) (hn : Nonnegative b)
    (hf : Continuous f) :
    Integrable (fun z : Vel × Direction =>
      weight γ b h v z.1 z.2.val * jump f v z.1 z.2.val) events := by
  have hj : Continuous (fun z : Vel × Direction => jump f v z.1 z.2.val) := by
    unfold jump postV postW
    fun_prop
  refine Integrable.mono' H ((measurable_weight hb γ h v).mul hj.measurable).aestronglyMeasurable ?_
  filter_upwards with z
  have hw := weight_nonneg hn γ h v z.1 z.2.val
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hw

/-- The full-sphere and folded polar criteria for absolute convergence agree. -/
theorem finite_iff (hb : Measurable b) (hn : Nonnegative b) (hf : Continuous f)
    (hi : AngularIdentity b h) :
    Finite γ b h f v ↔ BoltzmannChallenge.FiniteCollision γ (polarMeasure b h) f v := by
  let G := fun z : Vel × Direction => weight γ b h v z.1 z.2.val * size f v z.1 z.2.val
  have hs : Continuous (fun z : Vel × Direction => size f v z.1 z.2.val) := by
    unfold size postV postW
    fun_prop
  have hm : Measurable G := (measurable_weight hb γ h v).mul hs.measurable
  have hp : 0 ≤ᵐ[events] G := Eventually.of_forall fun z =>
    mul_nonneg (weight_nonneg hn γ h v z.1 z.2.val) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  change Integrable G events ↔ _
  rw [Integrable, and_iff_right hm.aestronglyMeasurable, hasFiniteIntegral_iff_ofReal hp,
    events, lintegral_prod _ hm.ennreal_ofReal.aemeasurable, BoltzmannChallenge.FiniteCollision]
  apply iff_of_eq
  congr 1
  apply lintegral_congr_ae
  have hv : ∀ᵐ w : Vel, w ≠ v := by simp [ae_iff]
  filter_upwards [hv] with w hw
  let F := fun σ : Vel => ENNReal.ofReal (|‖v - w‖ ^ γ| * size f v w σ)
  have hF : Measurable F := by
    unfold F size postV postW
    fun_prop
  have he : Function.Even F := by
    intro σ
    simp only [F, size, (exchange_post v w σ).1, (exchange_post v w σ).2,
      mul_comm (f (postV v w σ))]
  refine Eq.trans ?_ (hi (v - w) (sub_ne_zero.mpr hw.symm) F hF he)
  apply lintegral_congr
  intro σ
  dsimp only [G, weight, F]
  rw [← ENNReal.ofReal_mul (cut_nonneg hn _ _),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (v - w)) γ)]
  congr 1
  ring

end Boltzmann.Spherical
