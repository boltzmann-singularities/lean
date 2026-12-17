module

public import Boltzmann.Collision.Change
public import Boltzmann.Equation

/-!
# From finite scattering to integrable gain and loss

For `eq:boltz` (1.1) and the truncation step in `eq:change` we separate the
gain and the loss under the absolute integrability condition
`FiniteScattering`. `scatteringIntegral_eq_integral` identifies the
iterated integral in the equation with integration on the joint space.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter
open scoped ENNReal

/-- Test on the speed and outgoing velocities for the gain. -/
def gainTest (a : ℝ → ℝ) (g h : Vel → ℝ) (q : GainData) : ℝ :=
  a q.1 * (g q.2.2.2 * h q.2.2.1)

/-- The gain integrand on the incoming variables. -/
def gainIn (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (p : CollisionPoint) : ℝ :=
  gainTest a g h (before v p)

/-- The loss integrand on the incoming variables. -/
def lossIn (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (p : CollisionPoint) : ℝ :=
  a ‖v - p.1.1‖ * (g p.1.1 * h v)

/-- The gain integrand after changing variables. -/
def gainOut (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (p : CollisionPoint) : ℝ :=
  gainJac p * gainTest a g h (afterGain v p)

variable {a : ℝ → ℝ} {g h : Vel → ℝ} {v : Vel} {μ : Measure ℝ}

/-- Measurability of the gain test. -/
theorem measurable_gainTest (ha : Measurable a) (hg : Measurable g) (hh : Measurable h) :
    Measurable (gainTest a g h) := by
  unfold gainTest
  fun_prop

/-- Measurability of the gain before changing variables. -/
theorem measurable_gainIn (ha : Measurable a) (hg : Measurable g) (hh : Measurable h)
    (v : Vel) : Measurable (gainIn a g h v) :=
  (measurable_gainTest ha hg hh).comp (measurable_before v)

/-- Measurability of the gain after changing variables. -/
theorem measurable_gainOut (ha : Measurable a) (hg : Measurable g) (hh : Measurable h)
    (v : Vel) : Measurable (gainOut a g h v) :=
  measurable_gainJac.mul ((measurable_gainTest ha hg hh).comp (measurable_afterGain v))

/-- Measurability of the azimuth-independent loss. -/
theorem measurable_lossIn (ha : Measurable a) (hg : Measurable g) (h : Vel → ℝ) (v : Vel) :
    Measurable (lossIn a g h v) := by
  unfold lossIn
  fun_prop

variable [SFinite μ]

/-- Finiteness of the defining integral bounds the two terms individually. -/
theorem FiniteScattering.integrable_parts (hf : FiniteScattering a μ g h v)
    (ha : Measurable a) (hg : Measurable g) (hh : Measurable h) :
    Integrable (gainIn a g h v) (angularVolume v μ) ∧
      Integrable (lossIn a g h v) (angularVolume v μ) := by
  have hG := measurable_gainIn ha hg hh v
  have hL := measurable_lossIn ha hg h v
  have hM : Measurable (fun p => |gainIn a g h v p| + |lossIn a g h v p|) :=
    by
      simp only [← Real.norm_eq_abs]
      exact hG.norm.add hL.norm
  have hI : Integrable (fun p => |gainIn a g h v p| + |lossIn a g h v p|)
      (angularVolume v μ) := by
    refine ⟨hM.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)),
      lintegral_angularVolume v μ hM.ennreal_ofReal]
    simp only [gainIn, lossIn, gainTest, before, incoming, abs_mul, ← mul_add]
    simpa only [FiniteScattering, abs_mul] using hf
  constructor
  · exact hI.mono' hG.aestronglyMeasurable (ae_of_all _ fun _ =>
      (Real.norm_eq_abs _).trans_le (le_add_of_nonneg_right (abs_nonneg _)))
  · exact hI.mono' hL.aestronglyMeasurable (ae_of_all _ fun _ =>
      (Real.norm_eq_abs _).trans_le (le_add_of_nonneg_left (abs_nonneg _)))

/-- The transformed gain is integrable under the original finiteness assumption. -/
theorem FiniteScattering.integrable_gainOut (hf : FiniteScattering a μ g h v)
    (ha : Measurable a) (hg : Measurable g) (hh : Measurable h) :
    Integrable (gainOut a g h v) (angularVolume v μ) :=
  (integrable_change (measurable_gainTest ha hg hh)).mp (hf.integrable_parts ha hg hh).1

/-- Outer integrand in the original scattering formulation. -/
def scatterSlice (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v w : Vel) : ℝ :=
  a ‖v - w‖ * ∫ ρ, (∫ ω,
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    g (postW v w σ) * h (postV v w σ) - g w * h v ∂azimuth (v - w)) ∂μ

omit [SFinite μ] in
/-- The rate factor can be taken inside both angular integrals. -/
theorem scatterSlice_eq (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v w : Vel) :
    scatterSlice a μ g h v w =
      ∫ ρ, (∫ ω, (gainIn a g h v - lossIn a g h v) ((w, ρ), ω) ∂azimuth (v - w)) ∂μ := by
  unfold scatterSlice
  rw [← integral_const_mul]
  congr 1
  funext ρ
  rw [← integral_const_mul]
  simp only [Pi.sub_apply, gainIn, gainTest, before, incoming, lossIn, mul_sub]

/-- Outer integrability of the partner integral at finite scattering rate. -/
theorem FiniteScattering.integrable_slice (hf : FiniteScattering a μ g h v)
    (ha : Measurable a) (hg : Measurable g) (hh : Measurable h) :
    Integrable (scatterSlice a μ g h v) := by
  obtain ⟨hG, hL⟩ := hf.integrable_parts ha hg hh
  have hM := (measurable_gainIn ha hg hh v).sub (measurable_lossIn ha hg h v)
  have hS := (integrable_angularVolume_average (F := gainIn a g h v - lossIn a g h v)
    hM (hG.sub hL)).integral_prod_left
  exact hS.congr (ae_of_all _ fun w => (scatterSlice_eq a μ g h v w).symm)

/-- Equality with the integral over a single measure on the collision variables. -/
theorem scatteringIntegral_eq_integral (ha : Measurable a) (hg : Measurable g) (hh : Measurable h)
    (hf : FiniteScattering a μ g h v) :
    scatteringIntegral a μ g h v =
      ∫ p, (gainIn a g h v - lossIn a g h v) p ∂angularVolume v μ := by
  obtain ⟨hG, hL⟩ := hf.integrable_parts ha hg hh
  have hM := (measurable_gainIn ha hg hh v).sub (measurable_lossIn ha hg h v)
  rw [integral_angularVolume (F := gainIn a g h v - lossIn a g h v) hM (hG.sub hL)]
  exact integral_congr_ae (ae_of_all _ (scatterSlice_eq a μ g h v))

end Boltzmann
