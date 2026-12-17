module

public import Boltzmann.Geometry.GaussianIntegral
public import Boltzmann.Geometry.Envelope
public import Boltzmann.Uniqueness.Line

/-!
# The common collision rate for Gaussian comparison

Section 4, Proposition 3, cutoff remark after `eq:uniform`.
We use the sum of the Gaussian and polynomial rates. Its integral along
every characteristic has a uniform bound. Keeping both allows us to start
from a polynomial bound and contract the polynomial error while leaving
the target Gaussian intact.

Equation (4.6) (`eq:uniform`). See `Geometry.Gaussian.rate_bounds` and
`Geometry.Gaussian.line_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set Uniqueness
open scoped ENNReal

variable {p γ s : ℝ}

private theorem azimuth_measurable (v : Vel) {F : ℝ → Vel → ℝ → Vel → ℝ≥0∞}
    (hF : Measurable (fun a : ℝ × Vel × ℝ × Vel => F a.1 a.2.1 a.2.2.1 a.2.2.2)) :
    Measurable (fun a : ℝ × Vel × ℝ => ∫⁻ ω, F a.1 a.2.1 a.2.2 ω ∂azimuth (a.2.1 - v)) :=
  measurable_lintegral_azimuth (X := ℝ × Vel × ℝ) (e := fun a => a.2.1 - v)
    (by fun_prop) (F := fun a ω => F a.1 a.2.1 a.2.2 ω)
    (hF.comp (show Measurable (fun p : (ℝ × Vel × ℝ) × Vel =>
      (p.1.1, p.1.2.1, p.1.2.2, p.2)) by fun_prop))

/-- Time measurability of the positive collision integral along a line. -/
theorem measurable_line (μ : Measure ℝ) [SFinite μ] (v : Vel) {F : ℝ → Vel → ℝ → Vel → ℝ≥0∞}
    (hF : Measurable (fun a : ℝ × Vel × ℝ × Vel => F a.1 a.2.1 a.2.2.1 a.2.2.2)) :
    Measurable (fun t : ℝ => jumpIntegral μ v (F t)) := by
  have h₁ := azimuth_measurable v (F := F) hF
  have h₂ : Measurable (fun a : ℝ × Vel => ∫⁻ ρ, ∫⁻ ω, F a.1 a.2 ρ ω ∂azimuth (a.2 - v) ∂μ) :=
    (h₁.comp (show Measurable (fun a : (ℝ × Vel) × ℝ =>
      (a.1.1, a.1.2, a.2)) by fun_prop)).lintegral_prod_right'
  exact h₂.lintegral_prod_right'

/-- The sum of the two finite rates at the angular cutoff. -/
def rate (p γ : ℝ) {s : ℝ} (A : AngularLaw s false) : Gas := fun t x v =>
  (jumpIntegral A.μ v (gaussianTerm p γ (ell p γ s) t x v)).toReal +
  (large A.μ 0 p γ (ell p γ s) t x v).toReal

/-- Both rates are nonnegative. -/
theorem rate_nonneg (p γ : ℝ) (A : AngularLaw s false) (t : ℝ) (x v : Vel) :
    0 ≤ rate p γ A t x v := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Each summand is bounded by the rate before conversion to a real integral. -/
theorem rate_bounds (hp : Parameters p γ s false) (A : AngularLaw s false)
    (t : ℝ) (x v : Vel) :
    jumpIntegral A.μ v (gaussianTerm p γ (ell p γ s) t x v) ≤ ENNReal.ofReal (rate p γ A t x v) ∧
    large A.μ 0 p γ (ell p γ s) t x v ≤ ENNReal.ofReal (rate p γ A t x v) := by
  have hG := (gaussian_cutoff hp A t x v).trans_lt ENNReal.ofReal_lt_top
  have hW := (large_finite hp.p_gt hp.γ_gt hp.γ_le
    (by linarith [hp.far_degree_neg] : 3 < p - γ - (ell p γ s : ℝ)) A.ae_mem 0 t x v).trans_lt
      ENNReal.ofReal_lt_top
  rw [rate, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hG.ne, ENNReal.ofReal_toReal hW.ne]
  exact ⟨le_add_of_nonneg_right zero_le, le_add_of_nonneg_left zero_le⟩

/-- Uniform characteristic control of the combined rate. -/
theorem line_bound (hp : Parameters p γ s false) (A : AngularLaw s false) :
    ∃ L : ℝ, 0 < L ∧ LineBound (rate p γ A) L := by
  obtain ⟨C,hC,hc⟩ := large_cutoff_line hp A
  let D := gaussianAngleCoeff p γ (2 + lineMass 2) (ell p γ s) * (A.μ univ).toReal
  refine ⟨|D| + C, by positivity, fun y v => ?_⟩
  have hi := IntegralBound.toReal_of_lintegral
    (measurable_line A.μ v (F := fun t => gaussianTerm p γ (ell p γ s) t (y + t • v) v)
      (measurable_gaussianTerm p γ (ell p γ s) y v)) (abs_nonneg D)
    ((gaussian_cutoff_line hp A y v).trans (ENNReal.ofReal_le_ofReal (le_abs_self D)))
  have hj := IntegralBound.toReal_of_lintegral
    (measurable_large_line A.μ 0 p γ (ell p γ s) y v) hC.le (hc y v)
  exact ⟨(hi.add hj).integrable, (hi.add hj).le⟩

end Boltzmann.Geometry.Gaussian
