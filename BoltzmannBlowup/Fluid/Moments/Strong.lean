module

public import BoltzmannBlowup.Fluid.Moments.Flights

/-!
# Strong trace in the weighted phase norm

To obtain the trace in `th:main` (i) from the flight estimates in
`sec:perturbation`, return to fixed spatial coordinates using the argument
of Scheffé's lemma. Subtracting the absolute fluctuation at the moving time
from the absolute difference gives a quantity dominated by the absolute
fluctuation at the fixed time. Norm continuity, already obtained along
flights, supplies the other term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D : ℝ} {F : Gas}

/-- Difference of the absolute values controlled by the fixed endpoint. -/
theorem weight_reverse (j : ℝ) (f g : Vel → Vel → ℝ) (z : Phase) :
    |phaseWeight j (f - g) z - phaseWeight j (f - equilibrium) z| ≤
      phaseWeight j (g - equilibrium) z := by
  simp only [phaseWeight, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_pos (weight_pos _ _)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  have h := abs_abs_sub_abs_le_abs_sub
    (f z.1 z.2 - g z.1 z.2) (f z.1 z.2 - equilibrium z.1 z.2)
  rwa [sub_sub_sub_cancel_left, abs_sub_comm (equilibrium _ _)] at h

namespace Control

/-- The difference of two time slices is integrable with two moments. -/
theorem difference (h : Control ε T U B c D F) {s t : ℝ}
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) :
    Bound 2 (F s - F t) (D + D) := by
  have hd := (h.phase s hs).sub (h.phase t ht)
  rwa [sub_sub_sub_cancel_right] at hd

/-- Strong continuity with both velocity moments on the closed interval. -/
theorem strong (h : Control ε T U B c D F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    Tendsto (fun s => phaseNorm 2 (F s - F t)) (𝓝[Icc 0 U] t) (𝓝 0) := by
  let d (s : ℝ) := phaseWeight 2 (F s - F t) - phaseWeight 2 (F s - equilibrium)
  have h₁ (s) (hs : s ∈ Icc 0 U) : Integrable (d s) (volume.prod volume) :=
    (h.difference hs ht).integrable.sub (h.phase s hs).integrable
  have h₂ (s) (hs : s ∈ Icc 0 U) :
      (∫ z, d s z ∂volume.prod volume) + phaseNorm 2 (F s - equilibrium) =
        phaseNorm 2 (F s - F t) := by
    unfold d
    rw [integral_sub' (h.difference hs ht).integrable (h.phase s hs).integrable]
    exact sub_add_cancel _ _
  have h₃ : Tendsto (fun s => ∫ z, d s z ∂volume.prod volume)
      (𝓝[Icc 0 U] t) (𝓝 (∫ z, d t z ∂volume.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (phaseWeight 2 (F t - equilibrium))
      ?_ ?_ (h.phase _ ht).integrable (ae_of_all _ fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (h₁ s hs).aestronglyMeasurable
    · exact Eventually.of_forall fun s => ae_of_all _ fun z => weight_reverse _ _ _ _
    · have hc : ContinuousOn (fun s => F s z.1 z.2) (Icc 0 U) :=
        h.continuous.comp (f := fun s => (s,z)) (by fun_prop) (fun _ hs => ⟨hs,trivial⟩)
      have hl := (hc t ht).tendsto
      exact ((hl.sub_const (F t z.1 z.2)).abs.const_mul (bracket z.2 ^ (2 : ℝ))).sub
        ((hl.sub_const (M z.2)).abs.const_mul (bracket z.2 ^ (2 : ℝ)))
  have h₄ := h₃.add (h.norm_continuous t ht).tendsto
  rw [h₂ t ht, show phaseNorm 2 (F t - F t) = 0 by simp [phaseNorm]] at h₄
  exact h₄.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact h₂ s hs)

end Control

end BoltzmannBlowup.Fluid.Moments
