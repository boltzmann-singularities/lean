module

public import Boltzmann.Geometry.LargeSplit

/-!
# The part controlled by the ordinary estimate

Section 3, `eq:large` (3.3). Outside the two bracket-drop regions only the
angular tail is needed. The cut at δL gives the scale r/(δL). Applying
`ordinary_bound` after angular integration proves `broad_estimate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Set Filter
open scoped ENNReal

/-- Upper bound on the angular mass beyond a scaled jump threshold. -/
def TailBound (μ : Measure ℝ) (δ σ C : ℝ) : Prop :=
  ∀ a r : ℝ, 0 < a → 0 ≤ r → ∀ c : ℝ≥0∞,
    (∫⁻ ρ, if δ * a < r * ρ then c else 0 ∂μ) ≤
      c * ENNReal.ofReal (C * (r / a) ^ (2 * σ))

/-- In the non-cutoff case, integrating away from the pole has power cost. -/
theorem tail_bound_noncutoff {s δ σ : ℝ} (A : AngularLaw s true)
    (hσ : s ≤ σ) (hσ' : 0 < σ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ TailBound A.μ δ σ C := by
  obtain ⟨K, hK, h⟩ := A.tail_power_upper hσ hσ'
  refine ⟨K * (δ⁻¹) ^ (2 * σ), by positivity, fun a r ha hr c => ?_⟩
  rcases hr.eq_or_lt with hr|hr
  · subst r
    simp [not_lt_of_ge (mul_pos hδ ha).le]
  let R := r / (δ * a)
  have hR : 0 < R := by unfold R; positivity
  have he : (fun ρ => if δ * a < r * ρ then c else 0) =ᵐ[A.μ]
      (Ioc (1 / R) 1).indicator (fun _ => c) := by
    filter_upwards [A.ae_mem] with ρ hρ
    have hiff : δ * a < r * ρ ↔ ρ ∈ Ioc (1 / R) 1 := by
      rw [mem_Ioc, and_iff_left hρ.2, one_div, show R⁻¹ = δ * a / r by
        rw [show R = _ from rfl, inv_div], div_lt_iff₀ hr, mul_comm ρ]
    simp only [indicator, hiff]
  rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Ioc, setLIntegral_const]
  apply mul_le_mul_right
  rw [← ofReal_measureReal (A.finite_outer (show 0 < 1 / R by positivity)).ne]
  apply ENNReal.ofReal_le_ofReal
  refine (h R hR).trans_eq ?_
  rw [show R = δ⁻¹ * (r / a) by unfold R; field_simp,
    Real.mul_rpow (by positivity) (by positivity), mul_assoc]

/-- A finite angular law has no cost at zero threshold. -/
theorem tail_bound_cutoff (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) :
    TailBound μ δ 0 (μ.real univ) := by
  intro a r _ _ c
  refine (lintegral_mono (g := fun _ => c) fun ρ => ?_).trans ?_
  · split
    · exact le_rfl
    · exact bot_le
  simp only [mul_zero, Real.rpow_zero, mul_one, ofReal_measureReal (measure_ne_top μ univ), lintegral_const]
  exact le_rfl

/-- Nonnegativity of the coefficient for the part without large bracket changes. -/
theorem broadCoeff_nonneg (p : ℝ) : 0 ≤ broadCoeff p := by
  unfold broadCoeff
  positivity

/-- The angular tail times the loss weight is controlled by the ordinary integrand. -/
theorem broad_pointwise {μ : Measure ℝ} {δ σ C : ℝ} (hC : 0 ≤ C) (h : TailBound μ δ σ C)
    (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) :
    (∫⁻ ρ, ∫⁻ ω, broadTerm δ p γ l t x v z ρ ω ∂azimuth (z - v) ∂μ) ≤
      ENNReal.ofReal (broadCoeff p * C * ordinary γ σ l p t x v z) := by
  simp only [broadTerm, lintegral_const, measure_univ, mul_one]
  refine (h (L x v) ‖z - v‖ (L_pos _ _) (norm_nonneg _) _).trans ?_
  have hb := broadCoeff_nonneg p
  have hl := lossWeight_nonneg p γ l t x v z
  rw [← ENNReal.ofReal_mul (mul_nonneg hb hl)]
  apply ENNReal.ofReal_le_ofReal
  rw [ordinary, ← lossWeight_eq]
  linarith only [mul_nonneg (mul_nonneg hb hC) hl]

/-- After integration in z the angular-tail term has the required weight. -/
theorem broad_estimate {μ : Measure ℝ} {δ σ C : ℝ} (hC : 0 ≤ C) (h : TailBound μ δ σ C)
    {p γ t M : ℝ} {l : ℕ} {x v : Vel} (hO : IntegralBound (ordinary γ σ l p t x v) M volume) :
    jumpIntegral μ v (broadTerm δ p γ l t x v) ≤ ENNReal.ofReal (broadCoeff p * C * M) := by
  have h₀ := mul_nonneg (broadCoeff_nonneg p) hC
  refine (lintegral_mono (fun z => broad_pointwise hC h p γ l t x v z)).trans ?_
  exact (hO.const_mul h₀).lintegral (fun z => mul_nonneg h₀ (ordinary_nonneg _ _ _ _ _ _ _ _))

end Boltzmann.Geometry
