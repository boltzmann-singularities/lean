module

public import Boltzmann.Construction.RadialControl
public import Boltzmann.Geometry.LargeDefs
public import Boltzmann.Angular.Taylor

/-!
# Azimuthal cancellation at small displacements

Section 4, (4.4) `eq:bilin`. Work first with a Banach-valued second argument. The
bound comes from the local velocity Hessian and a quadratic variation of the
radial multiplier. All constants are independent of the dimension of the range.
The azimuthal integral is taken before the angular integral.

Main declarations
* `angularDifference`
* `angularDifference_small`
* `angularDifference_absolute`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry
open scoped ENNReal

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {a : ℝ → ℝ} {h : Vel → B} {γ K M r ρ : ℝ} {v z : Vel}

/-- Azimuthal average at the outgoing velocity. -/
def velocityAverage (h : Vel → B) (v z : Vel) (ρ : ℝ) : B :=
  ∫ ω, h (v + jump v z ρ ω) ∂azimuth (z - v)

/-- The difference inside the angular integration of `eq:change`. -/
def angularDifference (a : ℝ → ℝ) (h : Vel → B) (v z : Vel) (ρ : ℝ) : B :=
  gainFactor a ‖z - v‖ ρ • velocityAverage h v z ρ - a ‖z - v‖ • h v

omit [NormedSpace ℝ B] in
/-- Integrability on a single azimuthal circle. -/
theorem integrable_velocityAverage (hh : Continuous h) (v z : Vel) (ρ : ℝ) :
    Integrable (fun ω => h (v + jump v z ρ ω)) (azimuth (z - v)) :=
  Angular.integrable_average (hh.comp (continuous_snd (X := Vel))) (0, v) (‖z-v‖ * ρ) (z-v)

/-- Integrating a strongly measurable family on varying axes preserves
strong measurability of Banach-valued observables. -/
theorem stronglyMeasurable_integral_azimuth {X : Type*} [MeasurableSpace X]
    {e : X → Vel} (he : Measurable e) {F : X → Vel → B}
    (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (fun x => ∫ ω, F x ω ∂azimuth (e x)) := by
  have h (x : X) : (∫ ω, F x ω ∂azimuth (e x)) = ∫ y, F x (tangentDir (e x) y) ∂ballLaw :=
    integral_map (measurable_tangentDir_left _).aemeasurable
      (hF.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  simp_rw [h]
  exact (hF.comp_measurable (measurable_fst.prodMk (measurable_tangentDir.comp
    ((he.comp measurable_fst).prodMk measurable_snd)))).integral_prod_right'

/-- Joint measurability under the angular integration, including the
dependence of the azimuth law on the relative velocity. -/
theorem measurable_velocityAverage (hh : Continuous h) (v : Vel) :
    StronglyMeasurable (fun p : Vel × ℝ => velocityAverage h v p.1 p.2) := by
  apply stronglyMeasurable_integral_azimuth (e := fun p : Vel × ℝ => p.1 - v)
    (measurable_fst.sub measurable_const) (F := fun p ω => h (v + jump v p.1 p.2 ω))
  apply Continuous.stronglyMeasurable
  unfold Function.uncurry jump
  fun_prop

/-- Measurability of the compensated integrand before angular integration. -/
theorem measurable_angularDifference (ha : Measurable a) (hh : Continuous h) (v : Vel) :
    StronglyMeasurable (fun p : Vel × ℝ => angularDifference a h v p.1 p.2) := by
  have hG : Measurable (fun p : Vel × ℝ => gainFactor a ‖p.1 - v‖ p.2) := by
    unfold gainFactor
    fun_prop
  have hA : Measurable (fun p : Vel × ℝ => a ‖p.1 - v‖) := by fun_prop
  exact (hG.stronglyMeasurable.smul (measurable_velocityAverage hh v)).sub
    (hA.stronglyMeasurable.smul stronglyMeasurable_const)

variable [CompleteSpace B]

/-- Taylor averaging in velocity variables alone. -/
theorem velocityAverage_sub_le (hh : ContDiff ℝ 2 h) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (h₂ : ∀ w, ‖w - v‖ ≤ ‖z-v‖ * ρ → ‖iteratedFDeriv ℝ 2 h w‖ ≤ M) :
    ‖velocityAverage h v z ρ - h v‖ ≤ M * (‖z-v‖ * ρ) ^ 2 := by
  let T := (‖z-v‖ * ρ) • fderiv ℝ h v
  have hT (ω : Vel) : T ω = fderiv ℝ h v (jump v z ρ ω) := by
    rw [jump, map_smul]
    rfl
  have he : (∫ ω, T ω ∂azimuth (z-v)) = 0 := by
    rw [T.integral_comp_comm (Angular.integrable_azimuth_id _), integral_azimuth_id, map_zero]
  have hf := integrable_velocityAverage hh.continuous v z ρ
  have hsub : Integrable (fun ω => h (v + jump v z ρ ω) - h v) (azimuth (z-v)) :=
    hf.sub (integrable_const _)
  have he' : (∫ ω, h (v + jump v z ρ ω) - h v - T ω ∂azimuth (z-v)) =
      velocityAverage h v z ρ - h v := by
    rw [integral_sub hsub (T.integrable_comp (Angular.integrable_azimuth_id _)),
      integral_sub hf (integrable_const _), he]
    simp [velocityAverage, integral_const]
  have hb : ∀ᵐ ω ∂azimuth (z-v),
      ‖h (v + jump v z ρ ω) - h v - T ω‖ ≤ M * (‖z-v‖ * ρ) ^ 2 := by
    filter_upwards [ae_jump v z hρ] with ω hω
    rw [hT, ← hω.1]
    exact Angular.quadratic_remainder hh hM (fun w hw => h₂ w (hw.trans_eq hω.1))
  rw [← he']
  simpa using norm_integral_le_of_norm_le_const hb

omit [CompleteSpace B] in
/-- Separate the azimuthal difference and the change of radial multiplier. -/
theorem angularDifference_split (ha : RadialControl a γ K) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (h : Vel → B) (v z : Vel) :
    ‖angularDifference a h v z ρ‖ ≤
      2 * K * ‖z-v‖ ^ γ * ‖velocityAverage h v z ρ - h v‖ +
        K * ‖z-v‖ ^ γ * ρ ^ 2 * ‖h v‖ := by
  rw [angularDifference, show gainFactor a ‖z - v‖ ρ • velocityAverage h v z ρ -
      a ‖z-v‖ • h v = gainFactor a ‖z-v‖ ρ • (velocityAverage h v z ρ - h v) +
        (gainFactor a ‖z-v‖ ρ - a ‖z-v‖) • h v by
          rw [smul_sub, sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha.gain (norm_nonneg _) hρ) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (ha.variation (norm_nonneg _) hρ) (norm_nonneg _))

/-- On a jump smaller than the chosen velocity scale, the compensated
integrand is bounded by the sum of two angular second moments. -/
theorem angularDifference_small {d : ℝ} (hd : 0 < d) (ha : RadialControl a γ K)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ 2 h) (h₀ : ‖h v‖ ≤ M)
    (h₂ : ∀ w, ‖w-v‖ ≤ ‖z-v‖ * ρ → ‖iteratedFDeriv ℝ 2 h w‖ ≤ M / d ^ 2) :
    ‖angularDifference a h v z ρ‖ ≤
      2 * K * ‖z-v‖ ^ γ * M * (ρ ^ 2 + (‖z-v‖ / d * ρ) ^ 2) := by
  have hK := ha.nonneg
  have hM := (norm_nonneg _).trans h₀
  have hav := velocityAverage_sub_le hh hρ.1.le (by positivity) h₂
  have hs := angularDifference_split ha hρ h v z
  refine (hs.trans (add_le_add (mul_le_mul_of_nonneg_left hav (by positivity))
    (mul_le_mul_of_nonneg_left h₀ (by positivity)))).trans ?_
  have he : M / d ^ 2 * (‖z-v‖ * ρ) ^ 2 = M * (‖z-v‖ / d * ρ) ^ 2 := by
    field_simp
  rw [he]
  linarith only [show 0 ≤ K * ‖z-v‖ ^ γ * M * ρ ^ 2 by positivity]

omit [CompleteSpace B] in
/-- Absolute bound used in the large-jump region and for finite angular
mass. No derivatives occur in this estimate. -/
theorem angularDifference_absolute (ha : RadialControl a γ K) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hh : Continuous h) (v z : Vel) :
    ‖angularDifference a h v z ρ‖ ≤
      ∫ ω, 2 * K * ‖z-v‖ ^ γ * (‖h v‖ + ‖h (v + jump v z ρ ω)‖) ∂azimuth (z-v) := by
  have hK := ha.nonneg
  have hf := (integrable_velocityAverage hh v z ρ).norm
  rw [integral_const_mul, integral_add (integrable_const _) hf, integral_const]
  simp only [probReal_univ, one_smul, mul_add]
  unfold angularDifference
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_comm]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (ha.loss (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (by linarith : K ≤ 2 * K) (by positivity))
  · exact mul_le_mul (ha.gain (norm_nonneg _) hρ) (norm_integral_le_integral_norm _)
      (norm_nonneg _) (by positivity)

end Boltzmann
