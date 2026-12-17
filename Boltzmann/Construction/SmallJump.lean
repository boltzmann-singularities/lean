module

public import Boltzmann.Construction.Cost
public import Boltzmann.Angular.Regularisation

/-!
# The small-jump part of the weighted bilinear estimate

Combining the local Taylor bound, (4.5) `eq:small`, and (3.2) `eq:ordinary` gives
a quantitative estimate uniform over all angular measure restrictions. The proof
keeps the absolute value outside the azimuthal average and inside both the
angular and partner integrals.

Main declarations
* `smallAngles_moments`
* `carlemanCost_noncutoff`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry
open scoped ENNReal

variable {p γ s σ δ t K C Cg Ch : ℝ} {i j l : ℕ}
variable {x v z : Vel} {μ : Measure ℝ}
variable {A : AngularLaw s true}

/-- The two angular second moments that arise after subtracting the loss.
The bound holds for arbitrary submeasures of the noncutoff angular law. -/
theorem smallAngles_moments (A : AngularLaw s true)
    (hσ : s ≤ σ) (hσ' : σ < 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ x v z,
      IntegralBound (fun ρ => ρ ^ 2 + (‖z-v‖ / L x v * ρ) ^ 2)
        (C * (1 + (‖z-v‖ / L x v) ^ (2 * σ))) (μ.restrict (smallAngles δ x v z)) := by
  obtain ⟨B, hB, h⟩ := A.small hσ hσ'
  let M := ∫ ρ : ℝ, ρ ^ 2 ∂A.μ
  have hM : 0 ≤ M := integral_nonneg sq_nonneg
  let D := B * δ ^ (2 - 2 * σ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨M + D, by positivity, fun {μ} hμ x v z => ?_⟩
  have hle := (Measure.restrict_le_self (μ := μ) (s := smallAngles δ x v z)).trans hμ
  have h₀ : IntegralBound (fun ρ : ℝ => ρ ^ 2) M (μ.restrict (smallAngles δ x v z)) :=
    ⟨A.integrable_sq.mono_measure hle,
      integral_mono_measure hle (Eventually.of_forall sq_nonneg) A.integrable_sq⟩
  have hL := L_pos x v
  let r := ‖z-v‖ / L x v
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ : IntegralBound (fun ρ : ℝ => (r * ρ) ^ 2)
      (D * r ^ (2 * σ)) (μ.restrict (smallAngles δ x v z)) := by
    refine ⟨?_, h hμ hr hδ _ ?_⟩
    · simpa only [mul_pow] using h₀.integrable.const_mul (r ^ 2)
    · intro ρ hρ
      refine ⟨hρ.1, ?_⟩
      rw [show r = _ from rfl, div_mul_eq_mul_div]
      exact (div_le_iff₀ hL).mpr hρ.2
  refine (h₀.add h₁).trans ?_
  change M + D * r ^ (2 * σ) ≤ (M + D) * (1 + r ^ (2 * σ))
  linarith only [hD, mul_nonneg hM (Real.rpow_nonneg hr (2 * σ))]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
variable {a : ℝ → ℝ} {h : Vel → B} {G : Vel → ℝ}

/-- Local hypotheses for the noncutoff second slot at a fixed velocity.
The Hessian is only required on the ball of radius L/16. -/
structure VelocityTaylor (p : ℝ) (j : ℕ) (t : ℝ) (x v : Vel) (C : ℝ) (h : Vel → B) :
    Prop extends VelocityBound p j t x C (fun w => ‖h w‖) where
  /-- Twice continuously differentiable in velocity. -/
  smooth : ContDiff ℝ 2 h
  /-- The second derivative has the normalized scale L⁻². -/
  hessian : ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
    ‖iteratedFDeriv ℝ 2 h w‖ ≤ C * bracket v ^ j * W p t x v / L x v ^ 2

/-- Normalised small-jump inequality before integrating in angle. -/
theorem smallAngles_pointwise (ha : RadialControl a γ K)
    (hg : VelocityBound p i t x Cg G) (hh : VelocityTaylor p j t x v Ch h)
    (hij : i + j ≤ l) (hδ : δ ≤ 1 / 16)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hq : ρ ∈ smallAngles δ x v z) :
    G z * ‖angularDifference a h v z ρ‖ ≤
      bilinearScale K Cg Ch (i+j) p t x v * lossWeight p γ l t x v z *
        (ρ ^ 2 + (‖z-v‖ / L x v * ρ) ^ 2) := by
  have hL := L_pos x v
  have h₂ : ∀ w, ‖w-v‖ ≤ ‖z-v‖ * ρ →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ Ch * bracket v ^ j * W p t x v / L x v ^ 2 := by
    intro w hw
    refine hh.hessian w ((hw.trans hq.2).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hδ hL.le]
  have hs := angularDifference_small hL ha hρ hh.smooth (hh.le v) h₂
  refine (mul_le_mul_of_nonneg_left hs (hg.positive z)).trans ?_
  rw [← mul_assoc (G z)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₀ := weighted_pair_envelope hg hh.nonneg hij
    (show ‖(0 : Vel)‖ ≤ ‖z-v‖ by simp) ha.nonneg γ
  simpa only [add_zero, div_self (W_pos p t x v).ne', mul_one] using h₀

/-- Convert a nonnegative real integral estimate into an extended integral
estimate without assuming that the smaller integrand is integrable. -/
theorem lintegral_ofReal_le_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hb : IntegralBound g C ν) (hg : ∀ z, 0 ≤ g z)
    (hf : ∀ᵐ z ∂ν, f z ≤ g z) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ ENNReal.ofReal C := by
  have he := ofReal_integral_eq_lintegral_ofReal hb.integrable (Eventually.of_forall hg)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb.le)
  rw [he]
  exact lintegral_mono_ae (hf.mono fun _ h => ENNReal.ofReal_le_ofReal h)

/-- Small jumps controlled by a multiple of the ordinary integrand of §3. -/
theorem smallAngles_cost (A : AngularLaw s true)
    (hσ : s ≤ σ) (hσ' : σ < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a : ℝ → ℝ} {γ K : ℝ}, RadialControl a γ K →
      ∀ {p t : ℝ} {x v : Vel} {i j l : ℕ} {Cg Ch : ℝ} {G : Vel → ℝ} {h : Vel → B},
      VelocityBound p i t x Cg G → VelocityTaylor p j t x v Ch h → i + j ≤ l → ∀ z,
      (∫⁻ ρ in smallAngles δ x v z,
        ENNReal.ofReal (G z * ‖angularDifference a h v z ρ‖) ∂μ) ≤
      ENNReal.ofReal (bilinearScale K Cg Ch (i+j) p t x v * C * ordinary γ σ l p t x v z) := by
  obtain ⟨C, hC, h⟩ := smallAngles_moments A hσ hσ' hδ₀
  refine ⟨C, hC, ?_⟩
  intro μ hμ a γ K ha p t x v i j l Cg Ch G h' hg hh hij z
  have hs := bilinearScale_nonneg ha.nonneg hg.nonneg hh.nonneg (i+j) p t x v
  have hw := lossWeight_nonneg p γ l t x v z
  have hb := (h hμ x v z).const_mul (mul_nonneg hs hw)
  apply lintegral_ofReal_le_bound (hb.trans ?_) (fun _ => by positivity)
  · have hρ := A.ae_mem.filter_mono
      (ae_mono ((Measure.restrict_le_self (μ := μ) (s := smallAngles δ x v z)).trans hμ))
    filter_upwards [hρ, ae_restrict_mem (measurableSet_smallAngles δ x v z)] with ρ hρ hq
    exact smallAngles_pointwise ha hg hh hij hδ hρ hq
  · rw [ordinary, lossWeight_eq]
    exact le_of_eq (by ring)

/-- The full noncutoff estimate split into the two geometric quantities.
Only the first term requires velocity derivatives. -/
theorem carlemanCost_noncutoff (A : AngularLaw s true)
    (hσ : s ≤ σ) (hσ' : σ < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a : ℝ → ℝ} {γ K : ℝ}, RadialControl a γ K →
      ∀ {p t : ℝ} {x v : Vel} {i j l : ℕ} {Cg Ch : ℝ} {G : Vel → ℝ} {h : Vel → B} {D : ℝ},
      VelocityBound p i t x Cg G → VelocityTaylor p j t x v Ch h → i + j ≤ l →
      IntegralBound (ordinary γ σ l p t x v) D volume →
      carlemanCost a μ G h v ≤ ENNReal.ofReal (bilinearScale K Cg Ch (i+j) p t x v) *
        (ENNReal.ofReal (C * D) + large A.μ δ p γ l t x v) := by
  obtain ⟨C, hC, hs⟩ := smallAngles_cost (B := B) A hσ hσ' hδ₀ hδ
  refine ⟨C, hC, ?_⟩
  intro μ hμ a γ K ha p t x v i j l Cg Ch G h D hg hh hij hd
  have hρ := A.ae_mem.filter_mono (ae_mono hμ)
  have hm : Measurable (fun z => ENNReal.ofReal (bilinearScale K Cg Ch (i+j) p t x v * C *
      ordinary γ σ l p t x v z)) :=
    (measurable_const.mul (measurable_ordinary γ σ l p t x v)).ennreal_ofReal
  have hscale := bilinearScale_nonneg ha.nonneg hg.nonneg hh.nonneg (i+j) p t x v
  have hsplit := carlemanCost_split ha hρ hh.smooth.continuous hg.positive δ x v hm
    (hs hμ ha hg hh hij)
  rw [mul_add]
  apply hsplit.trans
  apply add_le_add
  · rw [← ENNReal.ofReal_mul hscale, ← mul_assoc]
    have h₀ := mul_nonneg hscale hC.le
    exact lintegral_ofReal_le_bound (hd.const_mul h₀)
      (fun z => mul_nonneg h₀ (ordinary_nonneg _ _ _ _ _ _ _ z)) (Eventually.of_forall fun _ => le_rfl)
  · exact (absoluteLarge_le hρ hg hh.toVelocityBound hij ha.nonneg δ γ v).trans
      (mul_le_mul_right (large_mono hμ _ _ _ _ _ _ _) _)

end Boltzmann
