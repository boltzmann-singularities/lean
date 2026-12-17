module

public import Boltzmann.Construction.Weights
public import Boltzmann.Collision.Operator

/-!
# Absolute integrals after azimuthal cancellation

The estimates of (4.4) `eq:bilin` apply to the integral of the absolute value
after averaging in azimuth. On the complementary range of angles one can use
absolute values even before this averaging. We distinguish the two to retain
absolute convergence in the eventual noncutoff limit.

Main declarations
* `carlemanCost`
* `carlemanCost_cutoff`
* `carlemanCost_split`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry
open scoped ENNReal

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {a : ℝ → ℝ} {h : Vel → B} {G : Vel → ℝ}
variable {γ K C ρ p t Cg Ch : ℝ} {i j l : ℕ} {x v z : Vel} {μ : Measure ℝ}

/-- Integrate the norm of the difference after averaging over the azimuth. -/
def carlemanCost (a : ℝ → ℝ) (μ : Measure ℝ) (G : Vel → ℝ) (h : Vel → B) (v : Vel) :
    ℝ≥0∞ := ∫⁻ z, ∫⁻ ρ, ENNReal.ofReal (G z * ‖angularDifference a h v z ρ‖) ∂μ

/-- A bound on this positive integral implies the same bound on the original
operator, including its sign cancellation in the angular variable. -/
theorem carleman_le_cost (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) :
    ENNReal.ofReal |carleman a μ g h v| ≤ carlemanCost a μ (fun z => |g z|) h v := by
  rw [← Real.norm_eq_abs, ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [ENNReal.ofReal_mul (abs_nonneg (g z))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  simp_rw [← Real.norm_eq_abs, ofReal_norm]
  exact eNorm_integral_le_lintegral_eNorm (angularDifference a h v z)

/-- Convenience form for real bounds. -/
theorem abs_carleman_le {g h : Vel → ℝ} (hC : 0 ≤ C)
    (hc : carlemanCost a μ (fun z => |g z|) h v ≤ ENNReal.ofReal C) :
    |carleman a μ g h v| ≤ C :=
  (ENNReal.ofReal_le_ofReal_iff hC).mp ((carleman_le_cost _ _ _ _ _).trans hc)

/-- On every azimuthal circle the absolute gain and loss integral dominates
the norm of the compensated expression. -/
theorem angularDifference_cost (ha : RadialControl a γ K) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hh : Continuous h) (hg : 0 ≤ G z) (v : Vel) :
    ENNReal.ofReal (G z * ‖angularDifference a h v z ρ‖) ≤
      ∫⁻ ω, ENNReal.ofReal (absolutePair K γ G (fun w => ‖h w‖) v z ρ ω) ∂azimuth (z-v) := by
  have hK := ha.nonneg
  have hf := (integrable_velocityAverage hh v z ρ).norm
  have hi : Integrable (absolutePair K γ G (fun w => ‖h w‖) v z ρ) (azimuth (z-v)) :=
    (((integrable_const (‖h v‖)).add hf).const_mul (2 * K * ‖z-v‖ ^ γ)).const_mul (G z)
  have hp : 0 ≤ᵐ[azimuth (z-v)] absolutePair K γ G (fun w => ‖h w‖) v z ρ :=
    Eventually.of_forall fun ω => by
      change 0 ≤ G z * (2 * K * ‖z-v‖ ^ γ * (‖h v‖ + ‖h (v + jump v z ρ ω)‖))
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp]
  unfold absolutePair
  rw [integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (angularDifference_absolute ha hρ hh v z) hg)

/-- The finite-measure estimate needs no velocity derivatives. -/
theorem carlemanCost_cutoff (ha : RadialControl a γ K)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hg : VelocityBound p i t x Cg G) (hh : VelocityBound p j t x Ch (fun w => ‖h w‖))
    (hc : Continuous h) (hij : i + j ≤ l) (v : Vel) :
    carlemanCost a μ G h v ≤
      ENNReal.ofReal (bilinearScale K Cg Ch (i+j) p t x v) * large μ 0 p γ l t x v := by
  refine le_trans ?_ (absoluteLarge_le hμ hg hh hij ha.nonneg 0 γ v)
  rw [absoluteLarge_zero hμ]
  apply lintegral_mono
  intro z
  apply lintegral_mono_ae
  filter_upwards [hμ] with ρ hρ
  exact angularDifference_cost ha hρ hc (hg.positive z) v

/-- Small-angle set for the jump threshold, with positive ρ. -/
def smallAngles (δ : ℝ) (x v z : Vel) : Set ℝ :=
  {ρ | 0 < ρ ∧ ‖z-v‖ * ρ ≤ δ * L x v}

/-- Measurability of the threshold in the angular variable. -/
theorem measurableSet_smallAngles (δ : ℝ) (x v z : Vel) :
    MeasurableSet (smallAngles δ x v z) :=
  measurableSet_Ioi.inter (measurableSet_le (measurable_const.mul measurable_id) measurable_const)

/-- Split at the local velocity scale. The small-angle estimate can depend
on the partner velocity, but the constant is uniform in the angular cutoff. -/
theorem carlemanCost_split (ha : RadialControl a γ K)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (hc : Continuous h) (hg : ∀ z, 0 ≤ G z)
    (δ : ℝ) (x v : Vel) {F : Vel → ℝ≥0∞} (hm : Measurable F)
    (hs : ∀ z, (∫⁻ ρ in smallAngles δ x v z,
      ENNReal.ofReal (G z * ‖angularDifference a h v z ρ‖) ∂μ) ≤ F z) :
    carlemanCost a μ G h v ≤
      (∫⁻ z, F z) + absoluteLarge μ δ K γ G (fun w => ‖h w‖) x v := by
  rw [absoluteLarge, jumpIntegral, ← lintegral_add_left hm]
  apply lintegral_mono
  intro z
  dsimp only
  have hD := measurableSet_smallAngles δ x v z
  rw [← lintegral_add_compl _ hD]
  apply add_le_add (hs z)
  rw [← lintegral_indicator hD.compl]
  apply lintegral_mono_ae
  filter_upwards [hμ] with ρ hρ
  by_cases hq : δ * L x v < ‖z-v‖ * ρ
  · have hmem : ρ ∈ (smallAngles δ x v z)ᶜ := fun h => hq.not_ge h.2
    simp only [indicator_of_mem hmem, ite_eq_left hq]
    exact angularDifference_cost ha hρ hc (hg z) v
  · have hmem : ρ ∈ smallAngles δ x v z := ⟨hρ.1, le_of_not_gt hq⟩
    rw [indicator_of_notMem (notMem_compl_iff.mpr hmem)]
    exact zero_le

end Boltzmann
