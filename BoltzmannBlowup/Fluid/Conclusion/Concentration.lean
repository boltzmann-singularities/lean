module

public import BoltzmannBlowup.Fluid.Conclusion.Zero

/-!
# Singularity in the concentrating case

For the first alternative in Theorem 1(iv), `eq:split` retains a
positive fraction of the initial concentration. At zero velocity the
gain stays bounded. The loss forces the time derivative to tend to
negative infinity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Gain Mild

variable {ε T U B c δ : ℝ} {u : Field} {G H F : Gas} {d : Bool}

/-- A uniform positive lower Maxwellian bound also bounds the density from below. -/
theorem density_lower {f : Vel → ℝ} (hf : Integrable f) (hc : ∀ v, c*M v ≤ f v) :
    c ≤ mass f := by
  have hh := integral_mono (integrable_M.const_mul c) hf hc
  rwa [integral_const_mul, integral_M, mul_one] at hh

/-- The integral of the free pulse survives with a fixed positive coefficient. -/
theorem retained_density (h : Perturbation ε T U B c δ d G H F)
    (hH : Pulse.Bounds ε T δ d H) (hc : 0 < c) {t : ℝ} (ht : t ∈ Icc 0 U) (x : Vel)
    (hi : Integrable (F t x)) : c * rho H t x ≤ rho F t x := by
  unfold rho mass
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun v => mul_nonneg hc.le (hH.nonneg _ _ v))
    hi (.of_forall fun v => (h.retained t ht x v).1.trans (h.retained t ht x v).2)

/-- At fixed Knudsen number, divergence of the density forces divergence of
the time derivative in the opposite direction at the origin. -/
theorem concentration_derivative (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hB : 0 ≤ B) (hc : 0 < c) (h : Perturbation ε T U B c δ d G H F)
    (hr : Tendsto (fun t => rho F t 0) (𝓝[<] T) atTop) :
    Tendsto (fun t => deriv (fun s => F s 0 0) t) (𝓝[<] T) atBot := by
  obtain ⟨C, -, hC⟩ := gainZero_uniform h.toSolution hB
  have hh := hr.const_mul_atTop (mul_pos hc (M_pos 0))
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),
    hh.eventually (eventually_ge_atTop (C-b*ε^2)), hr.eventually (eventually_ge_atTop 0)]
    with t ht ht' ht₁ ht₂
  have hto : t ∈ Ioo 0 T := ⟨ht',ht⟩
  have htu : t ∈ Icc 0 U := ⟨hto.1.le, hto.2.le.trans hU⟩
  rw [(zero_velocity_equation h.toSolution hU hto 0).deriv, inv_mul_le_iff₀ (by positivity)]
  have hl := mul_le_mul_of_nonneg_right (h.lower t htu 0 0) ht₂
  rw [thermalTail_zero] at hl
  linarith only [ht₁,hl,(le_abs_self _).trans (hC t htu 0)]

/-- Any nonnegative pulse satisfying the free bounds and concentrating
at the origin forces concentration and time derivative blowup. -/
theorem concentrates_of_free (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hB : 0 ≤ B)
    (hc : 0 < c) (hH : Pulse.Bounds ε T δ false H)
    (hlim : Tendsto (fun t => rho H t 0) (𝓝[<] T) atTop)
    (h : Perturbation ε T U B c δ false G H F)
    (hf : ClassicalSolution ε T F) : Concentrates T F := by
  have hρ : Tendsto (fun t => rho F t 0) (𝓝[<] T) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hlim.const_mul_atTop hc)
    filter_upwards [eventually_before hT] with t ht
    exact retained_density h hH hc ⟨ht.1,ht.2.le.trans hU⟩ 0 (hf.collision _ ht 0).1
  exact ⟨hρ, concentration_derivative hε hT hU hB hc h hρ⟩

/-- The concentrating branch of the theorem. -/
theorem concentrates (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hB : 0 ≤ B) (hc : 0 < c)
    (hH : Pulse.Output ε T u false δ H) (h : Perturbation ε T U B c δ false G H F)
    (hf : ClassicalSolution ε T F) : Concentrates T F :=
  concentrates_of_free hε hT hU hB hc hH.toBounds (hH.concentration rfl) h hf

end BoltzmannBlowup.Fluid
