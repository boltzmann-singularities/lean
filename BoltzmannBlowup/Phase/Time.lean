module

public import BoltzmannBlowup.Phase.TimeGap

/-!
# Strong continuity of the free shear in Theorem 1

For `theo:main` (§2.5), `PhaseContinuousOn.shear` sends a continuous
curve in phase H^s in moving coordinates back to physical coordinates.
The proof compares the Fourier transforms at two times by an intermediate
term and controls the remaining shear using the two integrable parts from
`Phase.TimeGap`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology Set

namespace BoltzmannBlowup
namespace PhaseTime

private theorem scalar_bound (a b c : ℂ) :
    ‖a - c‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + (part b c + part c b)) := by
  have h := phase_norm_sub_sq (a - b) (c - b)
  rw [sub_sub_sub_cancel_right, norm_sub_rev c b] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (part_split _ _)) (by norm_num))

private theorem drift_bound_point {s u t T : ℝ} (hs : 0 ≤ s) (hu : |u| ≤ T) (ht : |t| ≤ T)
    (F G : Vel × Vel → ℂ) (p : Vel × Vel) :
    phaseGapDensity s (F ∘ phaseDrift u) (G ∘ phaseDrift t) p ≤
      2 * (2 + 2 * T ^ 2) ^ s *
      (phaseGapDensity s F G (phaseDrift u p) +
        (errorDensity s G (t - u) (phaseDrift u p) +
          errorDensity s G (u - t) (phaseDrift t p))) := by
  let C := (2 + 2 * T ^ 2) ^ s
  let a := F (phaseDrift u p)
  let b := G (phaseDrift u p)
  let c := G (phaseDrift t p)
  have hw := phaseWeight_nonneg s p
  have hu' := phaseWeight_le_drift hs hu p
  have ht' := phaseWeight_le_drift hs ht p
  simp only [errorDensity, phaseDrift_add, sub_add_cancel, phaseGapDensity, Function.comp_apply]
  calc
    _ ≤ phaseWeight s p * (2 * (‖a - b‖ ^ 2 + (part b c + part c b))) :=
      mul_le_mul_of_nonneg_left (scalar_bound a b c) hw
    _ = 2 * (phaseWeight s p * ‖a - b‖ ^ 2 +
        (phaseWeight s p * part b c + phaseWeight s p * part c b)) := by ring
    _ ≤ 2 * (C * phaseWeight s (phaseDrift u p) * ‖a - b‖ ^ 2 +
        (C * phaseWeight s (phaseDrift u p) * part b c +
          C * phaseWeight s (phaseDrift t p) * part c b)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hu' (sq_nonneg _))
        (add_le_add (mul_le_mul_of_nonneg_right hu' (part_nonneg _ _))
          (mul_le_mul_of_nonneg_right ht' (part_nonneg _ _)))) (by norm_num)
    _ = _ := by
      unfold a b c C
      ring

/-- The translated gap is controlled by the original gap and two
integrals which depend on the fixed representative G only. -/
theorem drift_bound {s u t T : ℝ} (hs : 0 ≤ s) (hu : |u| ≤ T) (ht : |t| ≤ T)
    {F G : Vel × Vel → ℂ} (hm : Measurable F) (hc : Continuous G)
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume))
    (hj : Integrable (fun p => phaseWeight s p * ‖G p‖ ^ 2) (volume.prod volume)) :
    (∫ p, phaseGapDensity s (F ∘ phaseDrift u) (G ∘ phaseDrift t) p ∂volume.prod volume) ≤
      2 * (2 + 2 * T ^ 2) ^ s *
        ((∫ p, phaseGapDensity s F G p ∂volume.prod volume) +
          ((∫ p, errorDensity s G (t - u) p ∂volume.prod volume) +
           (∫ p, errorDensity s G (u - t) p ∂volume.prod volume))) := by
  have h₀ := (measurePreserving_phaseDrift u).integrable_comp_of_integrable
    (phase_gap_integrable hm hc.measurable hi hj)
  have h₁ := (measurePreserving_phaseDrift u).integrable_comp_of_integrable
    (error_integrable hc hj (t - u))
  have h₂ := (measurePreserving_phaseDrift t).integrable_comp_of_integrable
    (error_integrable hc hj (u - t))
  refine (integral_mono_of_nonneg (Eventually.of_forall (phaseGapDensity_nonneg _ _ _))
    ((h₀.add (h₁.add h₂)).const_mul (2 * (2 + 2 * T ^ 2) ^ s))
    (Eventually.of_forall (drift_bound_point hs hu ht F G))).trans_eq ?_
  rw [integral_const_mul, integral_add' h₀ (h₁.add h₂), integral_add' h₁ h₂]
  simp only [Function.comp_apply, integral_phaseDrift]

end PhaseTime

/-- The distance integrals in the continuity assertion are genuine
absolutely convergent integrals on the stated time domain. -/
theorem PhaseContinuousOn.gap_integrable {s : ℝ} {F : ℝ → Vel × Vel → ℝ} {S : Set ℝ}
    (hf : PhaseContinuousOn s F S) (hm : ∀ t ∈ S, Measurable (F t))
    {u t : ℝ} (hu : u ∈ S) (ht : t ∈ S) :
    Integrable (fun p => phaseWeight s p *
      ‖phaseFourier (fun z => (F u z : ℂ)) p - phaseFourier (fun z => (F t z : ℂ)) p‖ ^ 2)
      (volume.prod volume) :=
  phase_gap_integrable (phase_fourier_measurable (hm u hu).complex_ofReal)
    (phase_fourier_measurable (hm t ht).complex_ofReal) (hf.1 u hu).2.2 (hf.1 t ht).2.2

/-- Returning from the moving coordinates preserves continuity in full
phase H^s. No assumption on the size of the time set or the spatial
support of the solution is needed. -/
theorem PhaseContinuousOn.shear {s : ℝ} {F : ℝ → Vel × Vel → ℝ} {S : Set ℝ}
    (hf : PhaseContinuousOn s F S) (hs : 0 ≤ s) (hm : ∀ t ∈ S, Measurable (F t)) :
    PhaseContinuousOn s (fun t p => F t (p.1 - t • p.2, p.2)) S := by
  refine ⟨fun t ht => (hf.1 t ht).shear hs (hm t ht) t, ?_⟩
  intro t ht
  let G := fun u => phaseFourier (fun z => (F u z : ℂ))
  let T := |t| + 1
  let C := 2 * (2 + 2 * T ^ 2) ^ s
  have ht' : |t| < T := lt_add_of_pos_right _ zero_lt_one
  have htime : Tendsto (fun u => u) (𝓝[S] t) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Continuous (G t) := phase_fourier_continuous (hm t ht).complex_ofReal
    (hf.1 t ht).1.ofReal
  have hg : Tendsto (fun u => ∫ p, phaseGapDensity s (G u) (G t) p ∂volume.prod volume)
      (𝓝[S] t) (𝓝 0) := hf.2 t ht
  have h₁ : Tendsto (fun u => t - u) (𝓝[S] t) (𝓝 0) := by
    simpa only [sub_self] using htime.const_sub t
  have h₂ : Tendsto (fun u => u - t) (𝓝[S] t) (𝓝 0) := by
    simpa only [sub_self] using htime.sub_const t
  have herr := PhaseTime.error_tendsto hc (hf.1 t ht).2.2
  have hlim := (hg.add ((herr.comp h₁).add (herr.comp h₂))).const_mul C
  rw [add_zero, add_zero, mul_zero] at hlim
  have he (u : ℝ) (p : Vel × Vel) :
      phaseFourier (fun z => (F u (z.1 - u • z.2, z.2) : ℂ)) p = G u (phaseDrift u p) :=
    phase_fourier_transport (fun z => (F u z : ℂ)) u p
  simp only [he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ =>
      integral_nonneg fun _ => mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)
  · filter_upwards [eventually_mem_nhdsWithin, htime.abs.eventually (gt_mem_nhds ht')]
      with u hu hu'
    exact PhaseTime.drift_bound hs hu'.le ht'.le
      (phase_fourier_measurable (hm u hu).complex_ofReal) hc (hf.1 u hu).2.2 (hf.1 t ht).2.2

end BoltzmannBlowup
