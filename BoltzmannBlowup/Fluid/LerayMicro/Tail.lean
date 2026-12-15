module

public import BoltzmannBlowup.Fluid.LerayMicro.Basic

/-!
# Velocity tails of a local concentration

For Remark 4 (`sec:conclude`), an integrable velocity profile controls
the energy up to a small excess. This reduces estimates of the
concentrated fraction to the finite phase boxes used in the short
flight criterion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Integrable velocity profiles, bounded on velocity balls. -/
structure Profile (W : Vel → ℝ) : Prop where
  /-- Positivity of the envelope. -/
  nonneg : ∀ v, 0 ≤ W v
  /-- Continuity of the profile. -/
  continuous : Continuous W
  /-- Finite total mass. -/
  integrable : Integrable W

/-- The profile outside a velocity ball. -/
def outside (W : Vel → ℝ) (A : ℝ) := (closedBall (0:Vel) A)ᶜ.indicator W

variable {W : Vel → ℝ} {H : Gas} {U A R C ε τ : ℝ}

/-- A single bound on the velocity box used for dispersion. -/
theorem Profile.bounded (h : Profile W) (A : ℝ) :
    ∃ B > (0:ℝ), ∀ v ∈ closedBall (0:Vel) A, W v ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Vel) A).exists_bound_of_continuousOn
    h.continuous.continuousOn
  exact ⟨|B|+1,by positivity,fun v hv => (le_abs_self _).trans
    ((hB v hv).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))⟩

/-- Tail integrals of the common velocity profile tend to zero. -/
theorem Profile.tail (h : Profile W) :
    Tendsto (fun A => ∫ v, outside W A v) atTop (𝓝 0) := by
  have hi (A : ℝ) : Integrable (outside W A) := h.integrable.indicator measurableSet_closedBall.compl
  have ht : Tendsto (fun A => ∫ v, outside W A v) atTop (𝓝 (∫ _ : Vel, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence W
      (.of_forall fun A => (hi A).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun v => ?_) h.integrable (.of_forall fun v => ?_)
    · exact (norm_indicator_le_norm_self W v).trans (Real.norm_of_nonneg (h.nonneg v)).le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖v‖] with A hA
      simp [outside,hA]
  simpa only [integral_zero] using ht

/-- The separable envelope has a uniform integrated tail on each time slab. -/
theorem Control.envelope_tail (h : Control C H) (hw : Profile W) (hU : 0 ≤ U) (A : ℝ) :
    Integrable (fun p => density H p.1 * outside W A p.2) (full U) ∧
    (∫ p, density H p.1 * outside W A p.2 ∂full U) ≤ U*C * ∫ v, outside W A v := by
  obtain ⟨hi,hc⟩ := h.density_slab hU
  have hv : Integrable (outside W A) := hw.integrable.indicator measurableSet_closedBall.compl
  refine ⟨hi.mul_prod hv,?_⟩
  rw [integral_prod_mul]
  exact mul_le_mul_of_nonneg_right hc (integral_nonneg (indicator_nonneg fun v _ => hw.nonneg v))

/-- On the velocity ball retain the exact high component. Elsewhere
charge the excess and the tail of the envelope. -/
theorem split_high (hτ : 0 < τ) (ε : ℝ) (H : Gas) (W : Vel → ℝ) (A : ℝ)
    (p : ST × Vel) :
    high ε τ H p ≤ (univ ×ˢ closedBall (0:Vel) A).indicator (high ε τ H) p +
      (excess W H p + density H p.1 * outside W A p.2) := by
  by_cases hv : p.2 ∈ closedBall (0:Vel) A
  · rw [indicator_of_mem (show p ∈ univ ×ˢ closedBall (0:Vel) A from ⟨trivial,hv⟩),
      outside,indicator_of_notMem (notMem_compl_iff.mpr hv),mul_zero,add_zero]
    exact le_add_of_nonneg_right (excess_nonneg ..)
  · rw [indicator_of_notMem (show p ∉ univ ×ˢ closedBall (0:Vel) A from fun h => hv h.2),
      zero_add,outside,indicator_of_mem (mem_compl hv)]
    exact (high_le hτ ..).trans (envelope W H p)

/-- Enlarge the spatial radius and reduce to the corresponding
bounded velocity region, with explicit tail and excess errors. -/
theorem Control.high_tail (h : Control C H) (hw : Profile W) (hU : 0 ≤ U) (hτ : 0 < τ)
    (hA : R ≤ A) (ε : ℝ) :
    (∫ p, high ε τ H p ∂cylinder U R) ≤
      (∫ p, high ε τ H p ∂phaseBox U A) +
      ((∫ p, excess W H p ∂full (U+1)) + U*C * ∫ v, outside W A v) := by
  have h₀ := h.high_int hτ ε hU
  have h₁ := h₀.mono_measure (cylinder_le U A)
  have h₂ := h.excess_int (add_nonneg hU zero_le_one) hw.continuous.measurable hw.nonneg
  have h₃ := h.envelope_tail hw hU A
  have h₄ : cylinder U R ≤ cylinder U A :=
    Measure.prod_mono (Measure.prod_mono le_rfl (Measure.restrict_mono_set _
      (closedBall_subset_closedBall hA))) le_rfl
  have hl := (cylinder_le U A).trans (full_mono (show U ≤ U+1 from
    le_add_of_nonneg_right zero_le_one))
  have hn := h₂.mono_measure hl
  have hm := h₃.1.mono_measure (cylinder_le U A)
  have hs : MeasurableSet ((univ : Set ST) ×ˢ closedBall (0:Vel) A) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  refine (integral_mono_measure h₄ (ae_of_all _ (high_nonneg hτ ε H)) h₁).trans ?_
  refine (integral_mono h₁ ((h₁.indicator hs).add (hn.add hm))
    (split_high hτ ε H W A)).trans ?_
  rw [integral_add' (h₁.indicator hs) (hn.add hm),integral_add' hn hm,integral_indicator hs]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · rw [cylinder,← Measure.prod_restrict,Measure.restrict_univ]
  · exact integral_mono_measure hl (ae_of_all _ (excess_nonneg W H)) h₂
  · refine (integral_mono_measure (cylinder_le U A) ?_ h₃.1).trans h₃.2
    exact ae_of_all _ fun _ => mul_nonneg (density_nonneg ..)
      (indicator_nonneg (fun v _ => hw.nonneg v) _)

end BoltzmannBlowup.Fluid.LerayMicro
