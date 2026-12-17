module

public import Boltzmann.Angular.Spread
public import Boltzmann.Angular.Convergence
public import Boltzmann.Collision.Scattering

/-!
# Strictly positive gain at a hypothetical zero

Section 5, Carleman's argument. At a zero of a nonnegative distribution
the loss vanishes. A fixed interval separated from the grazing pole
already gives a strictly positive gain. All finer truncations retain
this contribution, so the angular limit is strictly positive as well.

Theorem 1 (`theo:main`). See `HasCollision.truncation_le` and `HasCollision.positive_at_zero`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Topology Filter
open scoped ENNReal

/-- Monotonicity of the joint measure in the angular law. -/
theorem angularVolume_mono {μ ν : Measure ℝ} [SFinite ν] (v : Vel) (h : μ ≤ ν) :
    angularVolume v μ ≤ angularVolume v ν :=
  Measure.map_mono (Measure.prod_mono (Measure.prod_mono le_rfl h) le_rfl)
    (measurable_samplePoint v)

/-- Disintegration of an almost-everywhere assertion in the scattering variables. -/
theorem ae_angularVolume {v : Vel} {μ : Measure ℝ} [SFinite μ]
    {P : CollisionPoint → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ p ∂angularVolume v μ, P p) :
    ∀ᵐ w : Vel, ∀ᵐ ρ ∂μ, ∀ᵐ ω ∂azimuth (v - w), P ((w, ρ), ω) := by
  have h' := ae_of_ae_map (measurable_samplePoint v).aemeasurable h
  refine Measure.ae_ae_of_ae_prod (p := fun q : Vel × ℝ =>
    ∀ᵐ ω ∂azimuth (v - q.1), P (q, ω)) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with q hq
  exact (ae_map_iff (measurable_tangentDir_left _).aemeasurable
    (measurable_prodMk_left hP)).mpr hq

/-- A neighbourhood and a volume-almost-everywhere property have a common witness. -/
theorem exists_ae_near {b : Vel} {P Q : Vel → Prop} (hp : ∀ᶠ w in 𝓝 b, P w)
    (hq : ∀ᵐ w : Vel, Q w) : ∃ w, P w ∧ Q w := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hp
  let D := Metric.ball b δ
  have hD : 0 < volume D := volume.measure_pos_of_mem_nhds (Metric.ball_mem_nhds b hδ)
  have : (ae (volume.restrict D)).NeBot :=
    ae_neBot.mpr (Measure.measure_univ_pos.mp (by rw [Measure.restrict_apply_univ]; exact hD))
  obtain ⟨w, hw, hq'⟩ := ((ae_restrict_mem (μ := volume) (s := D) measurableSet_ball).and
    (ae_restrict_of_ae hq)).exists
  exact ⟨w, hsub hw, hq'⟩

variable {γ : ℝ} {μ : Measure ℝ} {g : Vel → ℝ} {v b : Vel} {a R : ℝ}

/-- At a zero of the density, the scattering integral is exactly the gain. -/
theorem scatteringIntegral_at_zero [SFinite μ] (hg : Measurable g) (hz : g v = 0)
    (hf : FiniteScattering (fun r => r ^ γ) μ g g v) :
    scatteringIntegral (fun r => r ^ γ) μ g g v =
      ∫ p, gainIn (fun r => r ^ γ) g g v p ∂angularVolume v μ := by
  rw [scatteringIntegral_eq_integral (by fun_prop) hg hg hf]
  simp only [Pi.sub_apply, lossIn, hz, mul_zero, sub_zero]

/-- Nonnegative gain in the original scattering variables. -/
theorem gainIn_nonneg (hn : ∀ v, 0 ≤ g v) :
    0 ≤ gainIn (fun r => r ^ γ) g g v := by
  intro p
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hn _) (hn _))

/-- The fixed interval in the positivity argument contributes strictly positive gain. -/
theorem positive_gain [SFinite μ] (hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hz : g v = 0) (hR : 0 < R) (hp : ∀ z, ‖z - b‖ < R → 0 < g z)
    (ha : 0 < a) (hμ : 0 < μ (Icc a 1)) (hv : ‖v - b‖ < stretch a * R)
    (hf : FiniteScattering (fun r => r ^ γ) (μ.restrict (Icc a 1)) g g v) :
    0 < scatteringIntegral (fun r => r ^ γ) (μ.restrict (Icc a 1)) g g v := by
  have hvb : v ≠ b := by
    rintro rfl
    exact (hp v (by rw [sub_self, norm_zero]; exact hR)).ne' hz
  rw [scatteringIntegral_at_zero hg hz hf]
  have hnn := gainIn_nonneg (γ := γ) (v := v) hn
  by_contra! hle
  have hzero := (integral_eq_zero_iff_of_nonneg hnn
    (hf.integrable_parts (by fun_prop) hg hg).1).mp (le_antisymm hle (integral_nonneg hnn))
  have he := ae_angularVolume (P := fun p => gainIn (fun r => r ^ γ) g g v p = 0)
    (measurableSet_eq_fun (measurable_gainIn (by fun_prop) hg hg v) measurable_const) hzero
  obtain ⟨w, ⟨hw, hw'⟩, he'⟩ := exists_ae_near (partners_near_centre ha hvb hv) he
  have : (ae (μ.restrict (Icc a 1))).NeBot :=
    ae_neBot.mpr (Measure.measure_univ_pos.mp (by rw [Measure.restrict_apply_univ]; exact hμ))
  obtain ⟨ρ, hρ, he''⟩ := ((ae_restrict_mem measurableSet_Icc).and he').exists
  obtain ⟨ω, ⟨hu, hz'⟩, he'''⟩ := ((hw' ρ hρ).and he'').exists
  exact (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) γ)
    (mul_pos (hp _ hz') (hp _ hu))).ne' he'''

/-- At a zero the whole collision operator dominates every angular truncation. -/
theorem HasCollision.truncation_le {q : ℝ} [SFinite μ] (hc : HasCollision γ μ g v q)
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) (hz : g v = 0) (ha : 0 < a) :
    scatteringIntegral (fun r => r ^ γ) (μ.restrict (Icc a 1)) g g v ≤ q := by
  apply ge_of_tendsto hc.2
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ha)] with r hr h
  rw [scatteringIntegral_at_zero hg hz (hc.1 a ha), scatteringIntegral_at_zero hg hz (hc.1 r hr)]
  apply integral_mono_measure (angularVolume_mono v (Measure.restrict_mono
    (Icc_subset_Icc h.le le_rfl) le_rfl))
  · exact Eventually.of_forall (gainIn_nonneg hn)
  · exact ((hc.1 r hr).integrable_parts (by fun_prop) hg hg).1

/-- For the limiting operator, positive gain from a ball excludes every
zero in its geometric expansion where the collision value is nonpositive. -/
theorem HasCollision.positive_at_zero {q : ℝ} [SFinite μ] (hc : HasCollision γ μ g v q)
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) (hz : g v = 0)
    (hR : 0 < R) (hp : ∀ z, ‖z - b‖ < R → 0 < g z)
    (ha : 0 < a) (hμ : 0 < μ (Icc a 1)) (hv : ‖v - b‖ < stretch a * R) :
    0 < q :=
  lt_of_lt_of_le (positive_gain hg hn hz hR hp ha hμ hv (hc.1 a ha))
    (hc.truncation_le hg hn hz ha)

end Boltzmann
