module

public import Boltzmann.Geometry.LargeDefs

/-!
# Changing the order of integration along a characteristic

Section 3, Lemma 2 (`lem:geometry`), `eq:large`. First take the time
integral at fixed velocities and angle, then integrate the incoming velocity
and azimuth at a fixed angle. The last integration is against the finite
angular law. All changes of order use Tonelli's theorem.

See `Geometry.jumpIntegral_time` and `Geometry.large_line_time`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Integrand of the large-jump term along a free line. -/
def largeLineTerm (δ p γ : ℝ) (l : ℕ) (y v : Vel) (t : ℝ) (z : Vel) (ρ : ℝ)
    (ω : Vel) : ℝ≥0∞ :=
  if δ * L (y + t • v) v < ‖z - v‖ * ρ then ENNReal.ofReal
    (‖z - v‖ ^ γ * W p t (y + t • v) z * (1 + ‖z - v‖ / bracket v) ^ l *
      (1 + W p t (y + t • v) (v + jump v z ρ ω) / W p t (y + t • v) v)) else 0

/-- Joint measurability in time, incoming velocity, angle and azimuth. -/
theorem measurable_largeLineTerm (δ p γ : ℝ) (l : ℕ) (y v : Vel) :
    Measurable (fun a : ℝ × Vel × ℝ × Vel => largeLineTerm δ p γ l y v a.1 a.2.1
      a.2.2.1 a.2.2.2) := by
  unfold largeLineTerm
  refine Measurable.ite (measurableSet_lt (by unfold L bracket; fun_prop) (by fun_prop))
    ?_ measurable_const
  unfold W H Y bracket jump
  fun_prop


private theorem measurable_azimuth_time (v : Vel) {F : ℝ → Vel → ℝ → Vel → ℝ≥0∞}
    (hF : Measurable (fun a : ℝ × Vel × ℝ × Vel => F a.1 a.2.1 a.2.2.1 a.2.2.2)) :
    Measurable (fun a : ℝ × Vel × ℝ => ∫⁻ ω, F a.1 a.2.1 a.2.2 ω ∂azimuth (a.2.1 - v)) :=
  measurable_lintegral_azimuth (X := ℝ × Vel × ℝ) (e := fun a => a.2.1 - v)
    (by fun_prop) (F := fun a ω => F a.1 a.2.1 a.2.2 ω)
    (hF.comp (show Measurable (fun p : (ℝ × Vel × ℝ) × Vel =>
      (p.1.1, p.1.2.1, p.1.2.2, p.2)) by fun_prop))

/-- Measurability of `eq:large` in time along a characteristic. -/
theorem measurable_large_line (μ : Measure ℝ) [SFinite μ] (δ p γ : ℝ) (l : ℕ) (y v : Vel) :
    Measurable (fun t => large μ δ p γ l t (y + t • v) v) := by
  have h₁ := measurable_azimuth_time v (F := largeLineTerm δ p γ l y v)
    (measurable_largeLineTerm δ p γ l y v)
  have h₂ : Measurable (fun a : ℝ × Vel => ∫⁻ ρ, ∫⁻ ω, largeLineTerm δ p γ l y v a.1 a.2 ρ ω
      ∂azimuth (a.2 - v) ∂μ) := (h₁.comp (show Measurable
    (fun p : (ℝ × Vel) × ℝ => (p.1.1, p.1.2, p.2)) by fun_prop)).lintegral_prod_right'
  exact h₂.lintegral_prod_right'

private theorem reorder_three (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    {G : ℝ → Vel → ℝ → ℝ≥0∞}
    (hG : Measurable (fun a : ℝ × Vel × ℝ => G a.1 a.2.1 a.2.2)) :
    (∫⁻ t, ∫⁻ z, ∫⁻ ρ, G t z ρ ∂μ ∂volume ∂ν) =
      ∫⁻ ρ, ∫⁻ z, ∫⁻ t, G t z ρ ∂ν ∂volume ∂μ := by
  have h₁ : Measurable (fun p : ℝ × Vel => ∫⁻ ρ, G p.1 p.2 ρ ∂μ) :=
    (hG.comp (show Measurable (fun a : (ℝ × Vel) × ℝ => (a.1.1, a.1.2, a.2))
      by fun_prop)).lintegral_prod_right'
  have h₂ : Measurable (fun p : ℝ × Vel => ∫⁻ t, G t p.2 p.1 ∂ν) :=
    (hG.comp (show Measurable (fun a : (ℝ × Vel) × ℝ => (a.2, a.1.2, a.1.1))
      by fun_prop)).lintegral_prod_right'
  rw [lintegral_lintegral_swap h₁.aemeasurable, lintegral_lintegral_swap
    (f := fun ρ z => ∫⁻ t, G t z ρ ∂ν) h₂.aemeasurable]
  exact lintegral_congr fun z => lintegral_lintegral_swap
    (hG.comp (show Measurable (fun a : ℝ × ℝ => (a.1, z, a.2)) by fun_prop)).aemeasurable


/-- Time and angle exchange in an integral with a varying azimuthal law. -/
theorem jumpIntegral_time (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (v : Vel)
    {F : ℝ → Vel → ℝ → Vel → ℝ≥0∞}
    (hF : Measurable (fun a : ℝ × Vel × ℝ × Vel => F a.1 a.2.1 a.2.2.1 a.2.2.2)) :
    (∫⁻ t, jumpIntegral μ v (F t) ∂ν) =
      ∫⁻ ρ, ∫⁻ z, ∫⁻ ω, ∫⁻ t, F t z ρ ω ∂ν ∂azimuth (z - v) ∂volume ∂μ := by
  refine (reorder_three μ ν (G := fun t z ρ => ∫⁻ ω, F t z ρ ω ∂azimuth (z - v))
    (measurable_azimuth_time v (F := F) hF)).trans ?_
  refine lintegral_congr fun ρ => lintegral_congr fun z => ?_
  exact lintegral_lintegral_swap (hF.comp
    (show Measurable (fun a : ℝ × Vel => (a.1, z, ρ, a.2)) by fun_prop)).aemeasurable

/-- Reorder `eq:large` along a free line to isolate the time integral. -/
theorem large_line_time (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (δ p γ : ℝ) (l : ℕ) (y v : Vel) :
    (∫⁻ t, large μ δ p γ l t (y + t • v) v ∂ν) =
      ∫⁻ ρ, ∫⁻ z, ∫⁻ ω, ∫⁻ t, largeLineTerm δ p γ l y v t z ρ ω
        ∂ν ∂azimuth (z - v) ∂volume ∂μ :=
  jumpIntegral_time μ ν v (F := largeLineTerm δ p γ l y v)
    (measurable_largeLineTerm δ p γ l y v)

end Boltzmann.Geometry
