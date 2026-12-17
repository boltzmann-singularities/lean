module

public import Boltzmann.Data.Povzner.Slice

/-!
# Passage to nonnegative moments by Fatou's lemma

The two uses in §5, `eq:mom` (5.1), are the increasing sequence of bounded tests
at fixed collision cutoff and the pointwise converging sequence of regularised
solutions. The bound includes absolute convergence.

The main results are `bound_of_tendsto` and `Slice.tendsto_pairing`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter Topology

/-- A uniform bound on nonnegative integrals persists under pointwise convergence. -/
theorem bound_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {F : ℕ → α → ℝ} {C : ℝ}
    (hF : ∀ n, IntegralBound (F n) C μ) (hn : ∀ n z, 0 ≤ F n z)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z))) :
    IntegralBound f C μ := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hF n).integrable.aestronglyMeasurable) (Eventually.of_forall ht (f := ae μ))
  have hf : 0 ≤ᵐ[μ] f := Eventually.of_forall fun z =>
    ge_of_tendsto (ht z) (Eventually.of_forall fun n => hn n z)
  have hlim : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal C := by
    have hh := lintegral_liminf_le' (u := atTop) (fun n =>
      (hF n).integrable.aemeasurable.ennreal_ofReal)
    simp only [(ENNReal.tendsto_ofReal (ht _)).liminf_eq] at hh
    exact hh.trans (liminf_le_of_frequently_le
      (Eventually.of_forall fun n => (hF n).lintegral (hn n)).frequently)
  have hi : Integrable f μ :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hf).mpr (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff ((hF 0).nonneg (hn 0))).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hf]

/-- The finite tests agree with a given unbounded power beyond a finite level
depending on the phase point. -/
theorem tendsto_cap (d : Mode) (n : ℕ) (t : ℝ) (x v : Vel) :
    Tendsto (fun m : ℕ => d.cap n m t x v) atTop (𝓝 (d.test n t x v)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (d.test n t x v))] with m hm
  exact (min_eq_left hm).symm

/-- Convergence of the capped moment when the full moment is finite. -/
theorem Slice.tendsto_pairing {p γ j A t : ℝ} {f : Vel → Vel → ℝ}
    (h : Slice p γ j A t f) (d : Mode) (n : ℕ)
    (hi : Integrable (fun z : Vel × Vel => d.test n t z.1 z.2 * f z.1 z.2)) :
    Tendsto (fun m : ℕ => pairing f (d.cap n m t)) atTop (𝓝 (pairing f (d.test n t))) := by
  unfold pairing
  refine tendsto_integral_of_dominated_convergence _ (fun m =>
    (h.integrable_cap d n (Nat.cast_nonneg m)).aestronglyMeasurable) hi ?_ ?_
  · intro m
    apply Eventually.of_forall
    intro z
    unfold Mode.cap
    rw [Real.norm_of_nonneg (mul_nonneg (capped_nonneg n (Nat.cast_nonneg m) _ _ _)
      (h.nonneg z.1 z.2))]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (h.nonneg _ _)
  · exact Eventually.of_forall fun z =>
      (tendsto_cap d n t z.1 z.2).mul tendsto_const_nhds

end Boltzmann.Povzner
