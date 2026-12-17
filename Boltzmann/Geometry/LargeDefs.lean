module

public import Boltzmann.Geometry.Ordinary
public import Boltzmann.Collision.Exchange
public import Boltzmann.Angular.Tail

/-!
# The large-jump integral

Section 3, `eq:large` (3.3). The nonnegative integrand is integrated with
`jumpIntegral`, first in the azimuth, then in ρ and then in z. Working
with the extended nonnegative reals keeps the estimates meaningful
before finiteness has been established. The decomposition isolates the
two cases where one of the outgoing brackets drops by a factor of two.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

/-- Velocity jump of the principal particle in `eq:change`. -/
def jump (v z : Vel) (ρ : ℝ) (ω : Vel) : Vel := (‖z - v‖ * ρ) • ω

/-- A physically possible jump has prescribed magnitude and is perpendicular. -/
theorem ae_jump (v z : Vel) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ᵐ ω ∂azimuth (z - v), ‖jump v z ρ ω‖ = ‖z - v‖ * ρ ∧
      ⟪z - v, jump v z ρ ω⟫ = 0 := by
  filter_upwards [ae_azimuth (z - v)] with ω hω
  simp only [jump, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hρ),
    hω.1, mul_one, real_inner_smul_right, hω.2, mul_zero, and_self]

/-- Positive integration in the variables of the Carleman representation. -/
def jumpIntegral (μ : Measure ℝ) (v : Vel) (F : Vel → ℝ → Vel → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ ρ, ∫⁻ ω, F z ρ ω ∂azimuth (z - v) ∂μ

/-- Joint measurability after integrating the azimuth on a varying axis. -/
theorem measurable_azimuth_jump (v : Vel)
    {F : Vel → ℝ → Vel → ℝ≥0∞} (hF : Measurable (fun p : Vel × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : Vel × ℝ => ∫⁻ ω, F p.1 p.2 ω ∂azimuth (p.1 - v)) := by
  have h : Measurable (Function.uncurry (fun (p : Vel × ℝ) (ω : Vel) => F p.1 p.2 ω)) := by
    let f := fun p : (Vel × ℝ) × Vel => (p.1.1, p.1.2, p.2)
    have hf : Measurable f := by unfold f; fun_prop
    exact hF.comp hf
  exact measurable_lintegral_azimuth (X := Vel × ℝ) (e := fun p => p.1 - v)
    (measurable_fst.sub measurable_const) (F := fun p ω => F p.1 p.2 ω) h

/-- Additivity for a jointly measurable first integrand. -/
theorem jumpIntegral_add (μ : Measure ℝ) [SFinite μ] (v : Vel)
    {F : Vel → ℝ → Vel → ℝ≥0∞} (hF : Measurable (fun p : Vel × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (G : Vel → ℝ → Vel → ℝ≥0∞) :
    jumpIntegral μ v (fun z ρ ω => F z ρ ω + G z ρ ω) =
      jumpIntegral μ v F + jumpIntegral μ v G := by
  have h₁ := measurable_azimuth_jump v (F := F) hF
  unfold jumpIntegral
  have h₂ : Measurable (fun z : Vel => ∫⁻ ρ, ∫⁻ ω, F z ρ ω ∂azimuth (z - v) ∂μ) :=
    h₁.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_add_left h₂ (fun z => ∫⁻ ρ, ∫⁻ ω, G z ρ ω ∂azimuth (z - v) ∂μ))
  refine lintegral_congr fun z => ?_
  have h₀ : Measurable (fun p : ℝ × Vel => F z p.1 p.2) :=
    hF.comp (show Measurable (fun p : ℝ × Vel => (z, p)) by fun_prop)
  have h₄ : Measurable (fun ρ => ∫⁻ ω, F z ρ ω ∂azimuth (z - v)) :=
    h₀.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_add_left (μ := μ) h₄
    (fun ρ => ∫⁻ ω, G z ρ ω ∂azimuth (z - v)))
  refine lintegral_congr fun ρ => ?_
  have h₃ : Measurable (F z ρ) := hF.comp
    (show Measurable (fun ω : Vel => (z, ρ, ω)) by fun_prop)
  exact lintegral_add_left h₃ (G z ρ)

/-- Product of the kinetic factors in `eq:large` before the spatial tail. -/
def kinetic (p γ : ℝ) (l : ℕ) (v z : Vel) : ℝ :=
  ‖z - v‖ ^ γ * bracket z ^ (-p) * (1 + ‖z - v‖ / bracket v) ^ l

/-- Nonnegative kinetic weight. -/
theorem kinetic_nonneg (p γ : ℝ) (l : ℕ) (v z : Vel) : 0 ≤ kinetic p γ l v z := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  unfold kinetic
  positivity

/-- The loss part before restricting the jump. -/
def lossWeight (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) : ℝ :=
  kinetic p γ l v z * H t x z ^ (-m p)

/-- The loss weight contains precisely the original partner weight. -/
theorem lossWeight_eq (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) :
    lossWeight p γ l t x v z = ‖z - v‖ ^ γ * W p t x z * (1 + ‖z - v‖ / bracket v) ^ l := by
  unfold lossWeight kinetic W
  ring

/-- Nonnegative loss weight. -/
theorem lossWeight_nonneg (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) :
    0 ≤ lossWeight p γ l t x v z :=
  mul_nonneg (kinetic_nonneg _ _ _ _ _) (Real.rpow_nonneg (bracket_pos _).le _)

/-- The gain part with the two bracket quotients written explicitly. -/
def gainWeight (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z q : Vel) : ℝ :=
  kinetic p γ l v z * (bracket v / bracket (v + q)) ^ p *
    (H t x z ^ (-m p) * (H t x v / H t x (v + q)) ^ m p)

/-- The quotients multiply to the ratio of weights in `eq:large`. -/
theorem gainWeight_eq (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z q : Vel) :
    gainWeight p γ l t x v z q = lossWeight p γ l t x v z *
      (W p t x (v + q) / W p t x v) := by
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have hh : 0 < H t x v := bracket_pos _
  have hh' : 0 < H t x (v + q) := bracket_pos _
  rw [gainWeight, lossWeight, W, W, Real.div_rpow hv.le hv'.le,
    Real.div_rpow hh.le hh'.le, Real.rpow_neg hv.le, Real.rpow_neg hv'.le,
    Real.rpow_neg hh.le, Real.rpow_neg hh'.le]
  field_simp

/-- The integral in `eq:large`. The angular restriction is equivalent to
δL < |q| for almost every direction by `ae_jump`. -/
def large (μ : Measure ℝ) (δ p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) : ℝ≥0∞ :=
  jumpIntegral μ v fun z ρ ω =>
    if δ * L x v < ‖z - v‖ * ρ then ENNReal.ofReal
      (‖z - v‖ ^ γ * W p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
        (1 + W p t x (v + jump v z ρ ω) / W p t x v)) else 0

/-- Coefficient in the region where neither bracket decreases too much. -/
def broadCoeff (p : ℝ) : ℝ := 1 + (2 : ℝ) ^ p * (2 : ℝ) ^ m p

/-- Coefficient from the spatial drop and the complementary velocity estimate. -/
def spatialCoeff (p : ℝ) : ℝ := (2 : ℝ) ^ p * (6 : ℝ) ^ m p

/-- Loss and gain without a large bracket decrease. -/
def broadTerm (δ p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) (ρ : ℝ) (_ : Vel) : ℝ≥0∞ :=
  if δ * L x v < ‖z - v‖ * ρ then
    ENNReal.ofReal (broadCoeff p * lossWeight p γ l t x v z) else 0

/-- A majorant in the case where H drops but V does not. The disjunction
retains the key geometric restriction relating the position to the speed. -/
def spatialTerm (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) (ρ : ℝ) (ω : Vel) : ℝ≥0∞ :=
  if bracket x ≤ 4 * (|1 - t| * ‖z - v‖) ∨ bracket v ≤ 2 * bracket z then
    ENNReal.ofReal (spatialCoeff p * kinetic p γ l v z *
      (ρ ^ m p * H t x (v + jump v z ρ ω) ^ (-m p))) else 0

/-- Gain term retained when V drops. The support restrictions are precisely
those needed after exchange of the two perpendicular variables. -/
def velocityTerm (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z q : Vel) : ℝ≥0∞ :=
  if bracket (v + q) < bracket v / 2 ∧ ‖q‖ ≤ ‖z - v‖ ∧ ⟪z - v, q⟫ = 0 then
    ENNReal.ofReal (gainWeight p γ l t x v z q) else 0

/-- Substitute the physical jump into the velocity-drop term. -/
def velocityJump (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) (ρ : ℝ) (ω : Vel) : ℝ≥0∞ :=
  velocityTerm p γ l t x v z (jump v z ρ ω)

/-- Joint measurability of the integrand without a large decrease. -/
theorem measurable_broadTerm (δ p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    Measurable (fun a : Vel × ℝ × Vel => broadTerm δ p γ l t x v a.1 a.2.1 a.2.2) := by
  unfold broadTerm
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
  unfold lossWeight kinetic H Y bracket
  fun_prop

/-- Joint measurability of the spatial-drop majorant. -/
theorem measurable_spatialTerm (p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    Measurable (fun a : Vel × ℝ × Vel => spatialTerm p γ l t x v a.1 a.2.1 a.2.2) := by
  unfold spatialTerm
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [ofPred_or]
    apply MeasurableSet.union
    · exact measurableSet_le measurable_const (by fun_prop)
    · exact measurableSet_le measurable_const (by unfold bracket; fun_prop)
  unfold kinetic H Y bracket jump
  fun_prop

/-- The velocity-drop term is measurable before the perpendicular exchange. -/
theorem measurable_velocityTerm (p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    Measurable (Function.uncurry (velocityTerm p γ l t x v)) := by
  unfold Function.uncurry velocityTerm
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [ofPred_and, ofPred_and]
    apply MeasurableSet.inter
    · exact measurableSet_lt (by unfold bracket; fun_prop) measurable_const
    · apply MeasurableSet.inter
      · exact measurableSet_le (by fun_prop) (by fun_prop)
      · apply IsClosed.measurableSet
        exact isClosed_eq (by fun_prop) continuous_const
  unfold gainWeight kinetic H Y bracket
  fun_prop

end Boltzmann.Geometry
