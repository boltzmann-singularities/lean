module

public import Boltzmann.Spherical.Kernel

/-!
# The physical angle measure after folding the sphere

Section 1, equation (1.1) (`eq:boltz`). Folding adds the cross sections
at opposite cosines. The factor of 2π in the resulting density accounts
for the mass of the azimuthal coordinate. In case (N) we use the
half-angle change of variables to prove finiteness at every positive
truncation, including the endpoint h = π/2.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory Set
open scoped Real ENNReal

variable {b : ℝ → ℝ} {s h : ℝ}

/-- Folding preserves Borel measurability. -/
theorem measurable_density (hb : Measurable b) : Measurable (density b) := by
  unfold density
  fun_prop

/-- Both cosines lie strictly between the poles on the physical half-interval. -/
theorem density_nonneg (hn : Nonnegative b) :
    ∀ θ ∈ Ioc (0 : ℝ) (π / 2), 0 ≤ density b θ := by
  intro θ hθ
  have h₀ : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have h₁ : Real.cos θ < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ.2 hθ.1
  have hp := hn (Real.cos θ) ⟨by linarith, h₁⟩
  have hm := hn (-Real.cos θ) ⟨by linarith, by linarith⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg hp hm)) hsin

/-- At height zero the half-interval measure is unchanged. -/
theorem polarMeasure_zero (b : ℝ → ℝ) :
    polarMeasure b 0 = BoltzmannChallenge.angular (density b) := by
  apply Measure.restrict_eq_self_of_ae_mem
  have hθ : ∀ᵐ θ ∂BoltzmannChallenge.angular (density b), θ ∈ Ioc (0 : ℝ) (π / 2) :=
    withDensity_absolutelyContinuous _ _ |>.ae_le (ae_restrict_mem measurableSet_Ioc)
  exact hθ.mono fun _ h => h.1.le

/-- The full folded measure is finite under Grad's cutoff. -/
theorem polarMeasure_cutoff (hc : BoltzmannChallenge.AngularCutoff (density b)) :
    IsFiniteMeasure (polarMeasure b 0) := by
  rw [polarMeasure_zero]
  constructor
  rw [BoltzmannChallenge.angular, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hc.2

/-- Away from the two poles the singular law has finite mass. In the
half-angle chart the retained interval is [tan(h/2), 1]. -/
theorem polarMeasure_noncutoff (hb : Measurable b) (hn : Nonnegative b)
    (hs : 0 ≤ s) (hs' : s < 1) (hc : BoltzmannChallenge.AngularNoncutoff (density b) s)
    (hh : h ∈ Ioc (0 : ℝ) (π / 2)) : IsFiniteMeasure (polarMeasure b h) := by
  let L : AngularLaw s true := {
    β := density b
    measurable := measurable_density hb
    nonneg := density_nonneg hn
    s_nonneg := hs
    s_lt := hs'
    noncutoff := fun _ => hc
    cutoff := fun h => Bool.noConfusion h }
  have hfin : L.truncatedAngle h univ < ∞ := by
    rw [L.truncatedAngle_eq hh, Measure.restrict_apply_univ]
    exact L.finite_outer_closed (rho_mem hh).1
  rw [AngularLaw.truncatedAngle, Measure.map_apply measurable_rho MeasurableSet.univ,
    preimage_univ] at hfin
  exact ⟨hfin⟩

end Boltzmann.Spherical
