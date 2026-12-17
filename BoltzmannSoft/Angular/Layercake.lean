module

public import BoltzmannSoft.Angular.Euclidean
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Rearrangement of three radial factors

Section 2.3, the rearrangement step preceding the use of `eq:log` (2.6).
Superlevel sets of radial decreasing functions are nested up to a possible
exceptional point at the origin. Thus the volume of a concentric triple
intersection is the minimum of the three volumes. Three applications of the
layer-cake identity give `lintegral_rearrangement_three` without smoothness or
integrability hypotheses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft.Rearrangement

variable {n : ℕ}
local notation "E" => Isotropy.Space n

/-- A radial set closed under decreasing the norm, up to the origin. -/
def Centered (S : Set E) : Prop :=
  ∀ ⦃u w : E⦄, u ≠ 0 → w ≠ 0 → ‖u‖ ≤ ‖w‖ → w ∈ S → u ∈ S

/-- Concentric intersections retain radial monotonicity. -/
theorem Centered.inter {S T : Set E} (hS : Centered S) (hT : Centered T) :
    Centered (S ∩ T) :=
  fun _ _ hu hw h hw' => ⟨hS hu hw h hw'.1, hT hu hw h hw'.2⟩

/-- The smaller of two concentric sets is their intersection a.e. -/
theorem Centered.volume_inter [NeZero n] {S T : Set E} (hS : Centered S) (hT : Centered T) :
    volume (S ∩ T) = min (volume S) (volume T) := by
  apply le_antisymm (le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right))
  by_cases h : ∀ u : E, u ≠ 0 → u ∈ S → u ∈ T
  · refine (min_le_left _ _).trans (measure_mono_ae ?_)
    filter_upwards [volume.ae_ne (0 : E)] with u hu
    exact fun hs => ⟨hs, h u hu hs⟩
  · push Not at h
    obtain ⟨u, hu, hs, ht⟩ := h
    refine (min_le_right _ _).trans (measure_mono_ae ?_)
    filter_upwards [volume.ae_ne (0 : E)] with w hw
    intro hw'
    have hn : ‖w‖ ≤ ‖u‖ := le_of_not_gt (fun h' => ht (hT hu hw h'.le hw'))
    exact ⟨hS hw hu hn hs, hw'⟩

private theorem layer_mul (μ : Measure E) {F G : E → ℝ}
    (hF : Measurable F) (hG : Measurable G) (h : ∀ u, 0 ≤ F u) :
    (∫⁻ u, ENNReal.ofReal (F u * G u) ∂μ) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ u in {w | a < F w}, ENNReal.ofReal (G u) ∂μ := by
  let ρ := fun u => ENNReal.ofReal (G u)
  have hm : Measurable ρ := hG.ennreal_ofReal
  calc
    _ = ∫⁻ u, ENNReal.ofReal (F u) ∂μ.withDensity ρ := by
      rw [lintegral_withDensity_eq_lintegral_mul μ hm hF.ennreal_ofReal]
      refine lintegral_congr fun u => ?_
      rw [ENNReal.ofReal_mul (h _), mul_comm]
      rfl
    _ = ∫⁻ a in Ioi (0 : ℝ), (μ.withDensity ρ) {w | a < F w} :=
      lintegral_eq_lintegral_meas_lt _ (ae_of_all _ h) hF.aemeasurable
    _ = _ := lintegral_congr fun a =>
      withDensity_apply ρ (measurableSet_lt measurable_const hF)

private theorem layer_three {F G H : E → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) (h₁ : ∀ u, 0 ≤ F u) (h₂ : ∀ u, 0 ≤ G u) (h₃ : ∀ u, 0 ≤ H u) :
    (∫⁻ u, ENNReal.ofReal (F u * (G u * H u))) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
        volume ({w | c < H w} ∩ {w | b < G w} ∩ {w | a < F w}) := by
  rw [layer_mul volume (G := fun u => G u * H u) hF (hG.mul hH) h₁]
  refine lintegral_congr fun a => ?_
  rw [layer_mul _ hG hH h₂]
  refine lintegral_congr fun b => ?_
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ h₃) hH.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hm : MeasurableSet {w | c < H w} := measurableSet_lt measurable_const hH
  rw [Measure.restrict_apply hm,
    Measure.restrict_apply (hm.inter (measurableSet_lt measurable_const hG))]

/-- A nonnegative decreasing factor. The value at 0 is immaterial,
which permits negative powers with Lean's real-power convention. -/
structure Radial (F : E → ℝ) : Prop where
  measurable : Measurable F
  nonneg : ∀ u, 0 ≤ F u
  decreasing : ∀ ⦃u w : E⦄, u ≠ 0 → w ≠ 0 → ‖u‖ ≤ ‖w‖ → F w ≤ F u

/-- Superlevels of a radial decreasing function are concentric. -/
theorem Radial.centered {F : E → ℝ} (hF : Radial F) (a : ℝ) :
    Centered {u | a < F u} :=
  fun _ _ hu hw h h' => lt_of_lt_of_le h' (hF.decreasing hu hw h)

/-- Independently moving each of three radial decreasing factors by
a measure-preserving map cannot increase their integrated product. -/
theorem lintegral_rearrangement_three [NeZero n] {F G H : E → ℝ}
    (hF : Radial F) (hG : Radial G) (hH : Radial H)
    {f g h : E → E} (hf : MeasurePreserving f) (hg : MeasurePreserving g)
    (hh : MeasurePreserving h) :
    (∫⁻ u, ENNReal.ofReal (F (f u) * (G (g u) * H (h u)))) ≤
      ∫⁻ u, ENNReal.ofReal (F u * (G u * H u)) := by
  rw [layer_three (F := fun u => F (f u)) (G := fun u => G (g u)) (H := fun u => H (h u))
    (hF.measurable.comp hf.measurable) (hG.measurable.comp hg.measurable)
    (hH.measurable.comp hh.measurable) (fun u => hF.nonneg _) (fun u => hG.nonneg _)
    (fun u => hH.nonneg _),
    layer_three hF.measurable hG.measurable hH.measurable hF.nonneg hG.nonneg hH.nonneg]
  refine lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => ?_
  rw [((hH.centered c).inter (hG.centered b)).volume_inter (hF.centered a),
    (hH.centered c).volume_inter (hG.centered b)]
  have h₁ : MeasurableSet {u | a < F u} := measurableSet_lt measurable_const hF.measurable
  have h₂ : MeasurableSet {u | b < G u} := measurableSet_lt measurable_const hG.measurable
  have h₃ : MeasurableSet {u | c < H u} := measurableSet_lt measurable_const hH.measurable
  rw [← hf.measure_preimage h₁.nullMeasurableSet, ← hg.measure_preimage h₂.nullMeasurableSet,
    ← hh.measure_preimage h₃.nullMeasurableSet]
  exact le_min (le_min (measure_mono (fun _ hu => hu.1.1)) (measure_mono (fun _ hu => hu.1.2)))
    (measure_mono (fun _ hu => hu.2))

end BoltzmannSoft.Rearrangement
