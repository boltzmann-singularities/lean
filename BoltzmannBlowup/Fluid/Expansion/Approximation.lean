module

public import BoltzmannBlowup.Fluid.Expansion.Estimates
public import BoltzmannBlowup.Fluid.Expansion.Path
public import BoltzmannBlowup.Fluid.Expansion.Statement
public import BoltzmannBlowup.Fluid.Expansion.Prepared

/-!
# Regular approximation for the Boltzmann equation

This concludes the construction in §2 (`sec:regular`, `eq:approx`).
Given a smooth viscosity-two trajectory we first bound the velocity
part of the leading mode. For each requested thermal accuracy we then
choose a sufficiently large static cutoff and a corresponding threshold
for the Knudsen number. The theorem `approximation` provides positive
prepared data, the approximate characteristic equation with controlled
collision sources, and the comparison with the leading hydrodynamic
moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open Energy BoltzmannBlowup.Fluid.Regular

/-- The approximate characteristic equation, together with its profile,
source and error bounds. -/
theorem controlled_equation {S ε B H W δ : ℝ} {U : Field} {p : Scalar}
    {r : Radius} (h : HydroSolution S U p)
    (hu : Controlled S (liftWeight (fun t x v => ⟪v, U t x⟫)) B)
    (hc : FixedControl S U p (cutoff r) H)
    (hw : Controlled S (liftWeight (scaledThermal U r)) W)
    (hr : 4 * W ≤ δ * r.val ^ 2) (hε : 0 < ε) (hε' : ε ≤ 1) (hb : ε * H ≤ 1)
    (a : Amplitude) (ha : a.val ^ 2 ≤ ε) :
    Approximation ε S (4 * B + 6) (correctionBound H)
      (correctionBound H * ε ^ 2 + δ * a.val ^ 2) (expansion ε S U p (cutoff r) a.val) := by
  let J := sample S U p (cutoff r) a.val
  exact ⟨hc.profile hu hε hε' hb a ha,
    fun t x => (J t x).source₁, fun t x => (J t x).source₂,
    fun t x => (J t x).source₃ ε, fun t x => (J t x).remainder ε,
    hc.source₁ a, hc.source₂ a, hc.source₃ a hε hε', hc.remainder hw hr a ha,
    expansion_equation h (cutoff_smooth r) hε a.val⟩

/-- A viscosity-two trajectory gives a regular Boltzmann approximation
with an arbitrarily small coefficient in the linear thermal error. -/
theorem approximation : ApproximationStatement := by
  intro S U p hS h
  obtain ⟨B, hB, hu⟩ := velocity_control h
  refine ⟨4 * B + 6, by positivity, fun δ hδ => ?_⟩
  obtain ⟨W, _, hw⟩ := (separated_thermal h).controlled
  obtain ⟨r, hr⟩ := choose_radius W hδ
  obtain ⟨H, hc⟩ := fixed_control h (cutoff_smooth r) (cutoff_compact r)
  have hV := (show 0 ≤ 10 * H from mul_nonneg (by norm_num) hc.nonneg).trans
    (correctionBound_ge hc.nonneg)
  refine ⟨correctionBound H, cutoff r, hV, cutoff_zero r, cutoff_abs r,
    cutoff_smooth r, cutoff_compact r, ?_⟩
  filter_upwards [eventually_small hc.nonneg] with ε hε
  obtain ⟨he, he', hb⟩ := hε
  refine ⟨datum_prepared ε (fun i => (h.velocity i).smooth 0 ⟨le_rfl, hS.le⟩)
    h.compact (cutoff_smooth r) (cutoff_compact r), fun a ha => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := amplitude_small he he' ha
  let α : Amplitude := ⟨a, ha₁⟩
  refine ⟨expansion ε S U p (cutoff r) a,
    controlled_equation h hu hc (hw r) hr he he' hb α ha₂,
    hc.initial hS.le ε α, fun t ht x => ?_⟩
  have hs := hc.slice ε α ht x
  exact ⟨hs.int, hs.le⟩

end BoltzmannBlowup.Fluid.Expansion
