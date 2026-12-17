module

public import Boltzmann.Construction.RealWeights
public import Boltzmann.Collision.Carleman

/-!
# Integrability after averaging in azimuth

For (4.4) `eq:bilin`, keep the angular subtraction inside the integral as
in (2.1) `eq:change`. The angular integral converges at every partner
velocity. The joint absolute integral in partner and angle variables is
controlled by the compensated cost. The first profile may be given up to
Lebesgue null sets. The cutoff argument uses Borel measurability of the
second profile so that the specified values can be integrated on circles.

Main declarations
* `CompensatedIntegral`
* `CompensatedIntegral.of_cost`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry Metric
open scoped ENNReal

/-- Convergence in the order of (2.1) and a bound on the integral of the
absolute value after the azimuthal average. -/
structure CompensatedIntegral (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ)
    (v : Vel) (B : ℝ) : Prop where
  /-- The outgoing profile is integrable on every azimuthal circle. -/
  azimuthal : ∀ z ρ, Integrable (fun ω => h (v + jump v z ρ ω)) (azimuth (z - v))
  /-- The averaged difference is integrable in angle at every partner. -/
  angular : ∀ z, Integrable (angularDifference a h v z) μ
  /-- The two remaining integration variables have a joint absolute integral. -/
  joint : Integrable (carlemanSlice a g h v) (volume.prod μ)
  /-- Integrability of the outer integral in (2.1). -/
  partner : Integrable (fun z => g z * ∫ ρ, angularDifference a h v z ρ ∂μ)
  /-- The stronger estimate, with absolute values after azimuthal cancellation. -/
  absolute : (∫ u, |carlemanSlice a g h v u| ∂volume.prod μ) ≤ B
  /-- The numerical bound in (4.4). -/
  bound : |carleman a μ g h v| ≤ B

namespace CompensatedIntegral

variable {a : ℝ → ℝ} {g h : Vel → ℝ} {v : Vel} {μ : Measure ℝ}
variable {γ K Ch B s : ℝ} {N : Bool}

/-- Joint measurability of the compensated expression for a Borel profile. -/
theorem measurable_difference (ha : Measurable a) (hh : Measurable h) (v : Vel) :
    StronglyMeasurable (fun p : Vel × ℝ => angularDifference a h v p.1 p.2) := by
  have hv : StronglyMeasurable (fun p : Vel × ℝ => velocityAverage h v p.1 p.2) := by
    apply stronglyMeasurable_integral_azimuth (e := fun p : Vel × ℝ => p.1 - v)
      (measurable_fst.sub measurable_const) (F := fun p ω => h (v + jump v p.1 p.2 ω))
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry jump
    fun_prop
  have hG : Measurable (fun p : Vel × ℝ => gainFactor a ‖p.1 - v‖ p.2) := by
    unfold gainFactor
    fun_prop
  have hA : Measurable (fun p : Vel × ℝ => a ‖p.1 - v‖) := by fun_prop
  exact (hG.stronglyMeasurable.smul hv).sub
    (hA.stronglyMeasurable.smul stronglyMeasurable_const)

/-- Bounded Borel profiles have a genuine azimuthal average for every axis. -/
theorem circle (hh : Measurable h) (hb : ∀ w, ‖h w‖ ≤ Ch) (v z : Vel) (ρ : ℝ) :
    Integrable (fun ω => h (v + jump v z ρ ω)) (azimuth (z - v)) := by
  apply (integrable_const Ch).mono' _ (Eventually.of_forall fun _ => hb _)
  apply Measurable.aestronglyMeasurable
  unfold jump
  fun_prop

private theorem angle (A : AngularLaw s N) (hμ : μ ≤ A.μ) (ha : RadialControl a γ K)
    (hh : Measurable h) (hb : ∀ w, ‖h w‖ ≤ Ch) (ht : N = true → ContDiff ℝ 2 h)
    (v z : Vel) : Integrable (angularDifference a h v z) μ := by
  have hm : AEStronglyMeasurable (angularDifference a h v z) μ :=
    ((measurable_difference ha.measurable hh v).comp_measurable
      (measurable_prodMk_left (x := z))).aestronglyMeasurable
  have hρ := A.ae_mem.filter_mono (ae_mono hμ)
  have hK := ha.nonneg
  cases N with
  | false =>
    have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμ
    refine (integrable_const (2 * K * ‖z-v‖ ^ γ * Ch + K * ‖z-v‖ ^ γ * Ch)).mono' hm ?_
    filter_upwards [hρ] with ρ hρ
    have hv : ‖velocityAverage h v z ρ‖ ≤ Ch := by
      simpa only [velocityAverage, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := azimuth (z-v))
          (f := fun ω => h (v + jump v z ρ ω)) (Eventually.of_forall fun _ => hb _)
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs (a ‖z-v‖)]
    exact add_le_add (mul_le_mul (ha.gain (norm_nonneg _) hρ) hv (norm_nonneg _) (by positivity))
      (mul_le_mul (ha.loss (norm_nonneg _)) (hb v) (norm_nonneg _) (by positivity))
  | true =>
    have ht' := ht rfl
    obtain ⟨D, hD⟩ := (isCompact_closedBall v ‖z-v‖).exists_bound_of_continuousOn
      ((ht'.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn)
    let M := max ‖h v‖ D
    refine ((A.integrable_sq.mono_measure hμ).const_mul
      (2 * K * ‖z-v‖ ^ γ * M * (1 + ‖z-v‖^2))).mono' hm ?_
    filter_upwards [hρ] with ρ hρ
    refine (angularDifference_small (v := v) (z := z) (M := M) one_pos ha hρ ht'
      (le_max_left _ _) ?_).trans_eq (by ring)
    intro w hw
    rw [one_pow, div_one]
    apply le_max_of_le_right
    apply hD
    rw [mem_closedBall, dist_eq_norm]
    exact hw.trans (mul_le_of_le_one_right (norm_nonneg _) hρ.2)

/-- From a finite compensated cost to absolute convergence of each
successive integral. For a fixed partner the Hessian bound used for
angular integrability is obtained on a compact ball. -/
theorem of_cost (A : AngularLaw s N) (hμ : μ ≤ A.μ) (ha : RadialControl a γ K)
    (hg : AEMeasurable g volume) (hh : Measurable h) (hb : ∀ w, ‖h w‖ ≤ Ch)
    (ht : N = true → ContDiff ℝ 2 h) (hB : 0 ≤ B)
    (hc : carlemanCost a μ (fun z => |g z|) h v ≤ ENNReal.ofReal B) :
    CompensatedIntegral a μ g h v B := by
  have : SigmaFinite A.μ := by rw [A.μ_eq]; infer_instance
  have : SigmaFinite μ := Measure.sigmaFinite_of_le _ hμ
  let S := carlemanSlice a g h v
  have hm : AEStronglyMeasurable S (volume.prod μ) :=
    hg.aestronglyMeasurable.comp_fst.mul
      (measurable_difference ha.measurable hh v).aestronglyMeasurable
  have hle : (∫⁻ u, ENNReal.ofReal ‖S u‖ ∂volume.prod μ) ≤ ENNReal.ofReal B := by
    rw [lintegral_prod _ hm.aemeasurable.norm.ennreal_ofReal]
    simpa only [S, carlemanSlice, norm_mul, Real.norm_eq_abs, carlemanCost, angularDifference,
      velocityAverage, jump, smul_eq_mul, gainFactor, stretch] using hc
  have hi : Integrable S (volume.prod μ) :=
    ⟨hm, (hasFiniteIntegral_iff_norm _).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨circle hh hb v, angle A hμ ha hh hb ht v, hi, ?_, ?_, abs_carleman_le hB hc⟩
  · simpa only [S, carlemanSlice, angularDifference, velocityAverage, jump, smul_eq_mul,
      gainFactor, stretch, integral_const_mul] using hi.integral_prod_left
  · change (∫ u, ‖S u‖ ∂volume.prod μ) ≤ B
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_eq_lintegral_ofReal hi.norm
      (Eventually.of_forall fun _ => norm_nonneg _)]
    exact hle

end CompensatedIntegral
end Boltzmann
