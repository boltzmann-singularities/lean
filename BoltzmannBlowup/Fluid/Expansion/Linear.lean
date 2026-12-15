module

public import BoltzmannBlowup.Fluid.Expansion.Partner
public import BoltzmannBlowup.Fluid.Regular.Gamma

/-!
# Polynomial action of the linearised collision operator

For §2 (`sec:regular`, `eq:approx`) we work with a polynomial times
the square root Maxwellian. The graph `LinearAction` expresses the
result of applying the paper's linearised operator. The lemma
`LinearAction.of_averages` reduces it to two ordinary moment calculations.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

/-- Attach the square root Maxwellian to a velocity coefficient. -/
def weighted (f : Vel → ℝ) (v : Vel) : ℝ := sqrtM v * f v

/-- Polynomial factors preserve rapid decay. -/
theorem weighted_schwartz {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    ∃ F : SchwartzMap Vel ℝ, ∀ v, F v = weighted f v := by
  obtain ⟨F, hF⟩ := schwartz_sqrtM
  refine ⟨SchwartzMap.smulLeftCLM ℝ f F, fun v => ?_⟩
  simp only [SchwartzMap.smulLeftCLM_apply hf, hF, smul_eq_mul, weighted, mul_comm]

/-- A polynomial times the weight is bounded uniformly in velocity. -/
theorem weighted_bounded {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, |weighted f v| ≤ B := by
  obtain ⟨F, hF⟩ := weighted_schwartz hf
  refine ⟨SchwartzMap.seminorm ℝ 0 0 F, by positivity, fun v => ?_⟩
  rw [← hF, ← Real.norm_eq_abs]
  exact SchwartzMap.norm_le_seminorm ℝ F v

/-- Polynomial collision pairs are integrable. -/
theorem integrable_gamma_weighted {f g : Vel → ℝ} (hf : Function.HasTemperateGrowth f)
    (hg : Function.HasTemperateGrowth g) (v : Vel) :
    Integrable (gammaTerm (weighted f) (weighted g) v) collisionMeasure := by
  obtain ⟨_, _, hf'⟩ := weighted_bounded hf
  obtain ⟨_, _, hg'⟩ := weighted_bounded hg
  exact integrable_gammaTerm (continuous_sqrtM.mul hf.1.continuous)
    (continuous_sqrtM.mul hg.1.continuous) hf' hg' v

/-- The integrability condition for the linearised operator. -/
theorem integrable_linear {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) (v : Vel) :
    Integrable (gammaTerm sqrtM (weighted f) v) collisionMeasure := by
  obtain ⟨_, _, hf'⟩ := weighted_bounded hf
  obtain ⟨_, _, hm⟩ := sqrtM_bound
  exact integrable_gammaTerm continuous_sqrtM (continuous_sqrtM.mul hf.1.continuous) hm hf' v

/-- Factoring out the invariant product of the two Gaussian weights. -/
theorem gamma_weighted (f g : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    gammaTerm (weighted f) (weighted g) v p =
      sqrtM v * M p.1 * ((QplusTerm f g v p + QplusTerm g f v p) / 2 -
        (f v * g p.1 + g v * f p.1) / 2) := by
  have h (F G : Vel → ℝ) : QplusTerm (weighted F) (weighted G) v p =
      (sqrtM v * sqrtM p.1) * QplusTerm F G v p := by
    unfold QplusTerm weighted
    rw [mul_mul_mul_comm, sqrtM_pair]
  rw [gammaTerm, h, h, ← sqrtM_sq]
  unfold weighted
  ring

/-- Pointwise loss minus gain for one linearised collision. -/
theorem linear_integrand (f : Vel → ℝ) (v w : Vel) (σ : Direction) :
    gammaTerm sqrtM (weighted f) v (w, σ) =
      (-sqrtM v / 2) * ((f v + f w - postPair f v w σ) * M w) := by
  have h := gamma_weighted (fun _ => 1) f v (w, σ)
  rw [show weighted (fun _ => 1) = sqrtM from funext (fun _ => mul_one _)] at h
  rw [h]
  simp only [postPair, QplusTerm]
  ring

/-- Linearised operator applied to the weighted coefficient. -/
def lin (f : Vel → ℝ) (v : Vel) : ℝ := -2 * Γ sqrtM (weighted f) v

/-- The action of the linearised collision operator on one velocity mode. -/
structure LinearAction (f g : Vel → ℝ) : Prop where
  /-- Polynomial control before weighting. -/
  growth : Function.HasTemperateGrowth f
  /-- Explicit weighted result. -/
  apply : ∀ v, lin f v = weighted g v

namespace LinearAction

variable {f g F G : Vel → ℝ}

/-- Evaluate the collision integral by integrating first in the scattering direction. -/
theorem of_averages {m : ℝ} {A : Vel → Vel → ℝ} {R : Vel → ℝ}
    (hf : Function.HasTemperateGrowth f) (hm : Gaussian f m)
    (ha : ∀ v w, Angular (postPair f v w) (A v w)) (hr : ∀ v, Gaussian (A v) (R v))
    (he : ∀ v, f v + m - R v = g v) : LinearAction f g := by
  refine ⟨hf, fun v => ?_⟩
  have hσ (w : Vel) : (∫ σ, gammaTerm sqrtM (weighted f) v (w, σ) ∂scattering) =
      (-sqrtM v / 2) * ((f v + f w - A v w) * M w) := by
    simp_rw [linear_integrand]
    exact angular_integral (((angular_const (f v + f w)).sub (ha v w)).scale
      (M w * (-sqrtM v / 2)) |>.congr (by intro σ; ring) (by ring))
  have hw := ((gaussian_const (f v)).add hm).sub (hr v)
  have hi := integrable_linear hf v
  have hμ : collisionMeasure = (volume : Measure Vel).prod scattering := rfl
  rw [hμ] at hi
  rw [lin, Γ, hμ, integral_prod _ hi]
  simp_rw [hσ]
  rw [integral_const_mul, hw.integral, he, weighted]
  ring

/-- Equal representations of velocity coefficients give the same action. -/
theorem congr (h : LinearAction f g) (h₁ : ∀ v, f v = F v) (h₂ : ∀ v, g v = G v) :
    LinearAction F G := (funext h₁ : f = F) ▸ ((funext h₂ : g = G) ▸ h)

/-- Evaluation on a collision invariant. -/
theorem invariant (hf : Function.HasTemperateGrowth f)
    (h : ∀ v w σ, postPair f v w σ = f v + f w) :
    LinearAction f (fun _ => 0) := by
  refine ⟨hf, fun v => ?_⟩
  have hi : gammaTerm sqrtM (weighted f) v = 0 := by
    ext ⟨w, σ⟩
    rw [linear_integrand, h, sub_self, zero_mul, mul_zero]
    rfl
  simp only [lin, Γ, hi, Pi.zero_apply, integral_zero, weighted, mul_zero]

/-- Linearity in a pair of weighted coefficients. -/
theorem add (h : LinearAction f g) (H : LinearAction F G) :
    LinearAction (fun v => f v + F v) (fun v => g v + G v) := by
  refine ⟨h.growth.add H.growth, fun v => ?_⟩
  have hi (p : CollisionSpace) : gammaTerm sqrtM (weighted (fun v => f v + F v)) v p =
      gammaTerm sqrtM (weighted f) v p + gammaTerm sqrtM (weighted F) v p := by
    unfold gammaTerm QplusTerm weighted
    ring
  simp only [lin, Γ, hi]
  rw [integral_add (integrable_linear h.growth v) (integrable_linear H.growth v), mul_add]
  change lin f v + lin F v = _
  rw [h.apply, H.apply]
  unfold weighted
  ring

/-- Homogeneity of the action. -/
theorem scale (h : LinearAction f g) (a : ℝ) :
    LinearAction (fun v => a * f v) (fun v => a * g v) := by
  refine ⟨(Function.HasTemperateGrowth.const _).mul h.growth, fun v => ?_⟩
  have hi (p : CollisionSpace) : gammaTerm sqrtM (weighted (fun v => a * f v)) v p =
      a * gammaTerm sqrtM (weighted f) v p := by
    unfold gammaTerm QplusTerm weighted
    ring
  simp only [lin, Γ, hi, integral_const_mul]
  rw [mul_left_comm]
  change a * lin f v = _
  rw [h.apply]
  unfold weighted
  ring

/-- Evaluate on a finite family of velocity modes. -/
theorem sum {ι : Type*} (s : Finset ι) {P R : ι → Vel → ℝ}
    (h : ∀ i, LinearAction (P i) (R i)) :
    LinearAction (fun v => ∑ i ∈ s, P i v) (fun v => ∑ i ∈ s, R i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact invariant (Function.HasTemperateGrowth.const 0) (fun _ _ _ => rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end LinearAction

end BoltzmannBlowup.Fluid.Expansion
