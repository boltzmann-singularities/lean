module

public import BoltzmannBlowup.Fluid.Pulse.Superposition
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Lower semicontinuity for the infinite superposition

Fatou's lemma passes the finite-sum estimates in `eq:data` and
`eq:free` to the infinite pulse. We use the extended Lᵖ norm to retain
the integrability statement in the limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

open scoped ENNReal

/-- An eventual uniform bound passes to a pointwise limit of finite Lᵖ functions. -/
theorem lp_closed {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} {f : ℕ → X → E} {g : X → E} {C : ℝ}
    (hf : ∀ j, MemLp (f j) p μ) (hg : AEStronglyMeasurable g μ)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hc : ∀ᶠ j in atTop, (eLpNorm (f j) p μ).toReal ≤ C) :
    MemLp g p μ ∧ (eLpNorm g p μ).toReal ≤ C := by
  obtain ⟨j,hj⟩ := hc.exists
  have hC := ENNReal.toReal_nonneg.trans hj
  have hb : ∀ᶠ j in atTop, eLpNorm (f j) p μ ≤ ENNReal.ofReal C := by
    filter_upwards [hc] with j h
    simpa only [ENNReal.ofReal_toReal (hf j).eLpNorm_ne_top] using ENNReal.ofReal_le_ofReal h
  have h := (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j => (hf j).aestronglyMeasurable) g hg (ae_of_all _ ht)).trans
      (liminf_le_of_frequently_le hb.frequently)
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

/-- Measurability of the weighted phase integrand. -/
theorem phase_continuous {f : Vel → Vel → ℝ} (hf : Continuous (Function.uncurry f)) (j : ℝ) :
    Continuous (phaseWeight j f) :=
  ((bracket_contDiff.continuous.comp continuous_snd).rpow_const
    (fun p => Or.inl (bracket_pos p.2).ne')).mul hf.abs

/-- Nonnegativity of all weighted phase integrands. -/
theorem phase_nonneg (f : Vel → Vel → ℝ) (j : ℝ) (p : Phase) : 0 ≤ phaseWeight j f p :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (abs_nonneg _)

private theorem phase_eq_lp {f : Vel → Vel → ℝ} {j : ℝ}
    (hf : AEStronglyMeasurable (phaseWeight j f) (volume.prod volume)) :
    phaseNorm j f = (eLpNorm (phaseWeight j f) 1 (volume.prod volume)).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf, ← integral_norm_eq_lintegral_eNorm hf]
  change (∫ p, phaseWeight j f p ∂volume.prod volume) = _
  simp only [Real.norm_of_nonneg (phase_nonneg f j _)]

/-- Closedness of the weighted phase estimate under local stabilisation. -/
theorem phase_limit {F : ℕ → Vel → Vel → ℝ} {g : Vel → Vel → ℝ} {j C : ℝ}
    (hf : ∀ k, Integrable (phaseWeight j (F k)) (volume.prod volume) ∧ phaseNorm j (F k) ≤ C)
    (hg : Continuous (Function.uncurry g))
    (he : ∀ x v, ∀ᶠ k in atTop, F k x v = g x v) :
    Integrable (phaseWeight j g) (volume.prod volume) ∧ phaseNorm j g ≤ C := by
  have hm := (phase_continuous hg j).aestronglyMeasurable (μ := volume.prod volume)
  rw [← memLp_one_iff_integrable, phase_eq_lp hm]
  refine lp_closed (f := fun k => phaseWeight j (F k))
    (fun k => memLp_one_iff_integrable.mpr (hf k).1) hm ?_ ?_
  · intro p
    refine EventuallyEq.tendsto ?_
    filter_upwards [he p.1 p.2] with k hk
    rw [phaseWeight, phaseWeight, hk]
  · exact Eventually.of_forall fun k =>
      (phase_eq_lp (hf k).1.aestronglyMeasurable).symm.trans_le (hf k).2

/-- Weighted L¹ bound for an arbitrary finite sum, without a sign assumption. -/
theorem phase_finite {F : ℕ → Vel → Vel → ℝ} {g : Vel → Vel → ℝ} {j : ℝ}
    {a : ℕ → ℝ} {I : Finset ℕ} (hg : Continuous (Function.uncurry g))
    (he : ∀ x v, g x v = ∑ k ∈ I, F k x v)
    (hf : ∀ k ∈ I, Integrable (phaseWeight j (F k)) (volume.prod volume) ∧
      phaseNorm j (F k) ≤ a k) :
    Integrable (phaseWeight j g) (volume.prod volume) ∧ phaseNorm j g ≤ ∑ k ∈ I, a k := by
  let f (k : ℕ) := phaseWeight j (F k)
  have hi (k : ℕ) (hk : k ∈ I) : Integrable (f k) (volume.prod volume) := (hf k hk).1
  have hsum := integrable_finsetSum I hi
  have hle (p : Phase) : phaseWeight j g p ≤ ∑ k ∈ I, f k p := by
    simp only [f, phaseWeight, he, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (Real.rpow_nonneg (bracket_pos _).le _)
  have hgi := hsum.mono' (phase_continuous hg j).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (phase_nonneg _ _ _)]; exact hle p)
  refine ⟨hgi, (integral_mono hgi hsum hle).trans ?_⟩
  rw [integral_finsetSum I hi]
  exact Finset.sum_le_sum fun k hk => (hf k hk).2

end BoltzmannBlowup.Fluid.Pulse
