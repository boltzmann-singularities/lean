module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Dominance

/-!
# Integrated comparisons for the nonlinear Gaussian moments

The estimates of `eq:control` give a bounded additive error from
above and a positive multiplicative lower bound. Finite terminal
limits pass by dominated convergence. Infinite velocity integrals
pass by monotonicity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T m : ℝ} {H F : Gas}

/-- Finiteness of the central moment transfers to the gas. -/
theorem Linked.finite (h : Linked T m H F) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hi : Integrable (weighted m H t)) : Integrable (weighted m F t) := by
  obtain ⟨A,_,g,hg,hu⟩ := h.upper
  refine (hg.add (hi.const_mul A)).mono' (h.measurable t ht) (.of_forall (fun v => ?_))
  rw [Real.norm_of_nonneg (h.nonneg t ht v)]
  exact hu t ht v

/-- Comparison of the integrated moments, with a uniformly bounded
additive error only on the upper side. -/
theorem Linked.compare (h : Linked T m H F) :
    ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ t ∈ Icc 0 T,
      Integrable (weighted m H t) →
      c * moment m H t ≤ moment m F t ∧ moment m F t ≤ A * moment m H t + D := by
  obtain ⟨A,hA,g,hg,hu⟩ := h.upper
  obtain ⟨c,hc,hl⟩ := h.retained
  refine ⟨c,hc,A,hA,|∫ v, g v|,abs_nonneg _,?_⟩
  intro t ht hi
  have hf := h.finite ht hi
  unfold moment
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hi.const_mul c) hf (hl t ht)
  have hb := integral_mono hf (hg.add (hi.const_mul A)) (hu t ht)
  simp only [Pi.add_apply] at hb
  rw [integral_add hg (hi.const_mul _),integral_const_mul] at hb
  exact hb.trans (by rw [add_comm]; exact add_le_add_right (le_abs_self _) _)

/-- A finite terminal central moment has a positive limit after perturbation. -/
theorem Linked.bounded (h : Linked T m H F) (hT : 0 < T)
    (hi : Integrable (weighted m H T)) (hp : 0 < moment m H T)
    (hd : ∀ t v, weighted m H t v ≤ 4 * weighted m H T v) :
    Integrable (weighted m F T) ∧
    Tendsto (moment m F) (𝓝[<] T) (𝓝 (moment m F T)) ∧ 0 < moment m F T := by
  have ht : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  obtain ⟨c,hc,_,_,_,_,hl⟩ := h.compare
  refine ⟨h.finite ht hi,?_,(mul_pos hc hp).trans_le (hl T ht hi).1⟩
  obtain ⟨A,hA,g,hg,hu⟩ := h.upper
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Icc 0 T :=
    (eventually_before hT).mono (fun _ ht => ⟨ht.1,ht.2.le⟩)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := weighted m F) _ (htime.mono h.measurable) ?_
    (hg.add ((hi.const_mul 4).const_mul A)) (.of_forall h.limit)
  filter_upwards [htime] with t ht
  refine .of_forall (fun v => ?_)
  rw [Real.norm_of_nonneg (h.nonneg t ht v)]
  exact (hu t ht v).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hd t v) hA.le) _)

/-- Retention of a fixed fraction of the free pulse gives an extended
integral inequality even beyond the range of the remainder estimate. -/
theorem retained_integral {c : ℝ} (hc : 0 < c) {t : ℝ}
    (h : ∀ v, c * H t 0 v ≤ F t 0 v) (m : ℝ) :
    ENNReal.ofReal c * (∫⁻ v, ENNReal.ofReal (weighted m H t v)) ≤
      ∫⁻ v, ENNReal.ofReal (weighted m F t v) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun v => ?_)
  rw [← ENNReal.ofReal_mul hc.le,weighted,weighted,mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h v)
    (Real.rpow_nonneg (norm_nonneg _) _))

/-- Infinite nonnegative terminal integrals persist under perturbation. -/
theorem Linked.infinite (h : Linked T m H F) (hT : 0 < T)
    (hi : (∫⁻ v, ENNReal.ofReal (weighted m H T v)) = ⊤) :
    (∫⁻ v, ENNReal.ofReal (weighted m F T v)) = ⊤ := by
  obtain ⟨c,hc,hl⟩ := h.retained
  have he := ENNReal.mul_eq_top.mpr (Or.inl ⟨ENNReal.ofReal_ne_zero_iff.mpr hc,hi⟩)
  apply top_le_iff.mp
  refine he.ge.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun v => ?_)
  rw [← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hl T ⟨hT.le,le_rfl⟩ v)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
