module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Rates
public import BoltzmannBlowup.Fluid.FocusTrace.Cusp

/-!
# Sharp derivative and time increment at zero velocity

For the concentrating branch of `th:main`, the bounded zero-velocity
gain is lower order relative to the loss. The central rate therefore
also determines the sharp temporal Hölder exponent at the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T U B : ℝ} {H F : Gas}

private theorem at_zero (h : Mild.Solution ε T U B F) (hU : T ≤ U) :
    ContinuousOn (fun t => F t 0 0) (Icc 0 T) :=
  h.continuous.comp (f := fun t => (t,0,0)) (by fun_prop)
    (fun _ ht => ⟨⟨ht.1,ht.2.trans hU⟩,trivial⟩)

/-- At zero velocity the loss controls the derivative asymptotically
with proportionality constant F(T,0,0)/ε². -/
theorem Rates.loss_ratio (h : Rates T false H F) (hT : 0 < T)
    (hU : T ≤ U) (hB : 0 ≤ B) (hf : Mild.Solution ε T U B F) :
    Tendsto (fun t => -deriv (fun s => F s 0 0) t / rho F t 0)
      (𝓝[<] T) (𝓝 (F T 0 0 / ε^2)) := by
  have hr := h.density.tendsto
  have hv : Tendsto (fun t => F t 0 0) (𝓝[<] T) (𝓝 (F T 0 0)) := by
    refine ((at_zero hf hU) T ⟨hT.le,le_rfl⟩).mono_left ?_
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((eventually_before hT).mono fun _ ht => ⟨ht.1,ht.2.le⟩))
  obtain ⟨C,_,hC⟩ := gainZero_uniform hf hB
  have hg : Tendsto (fun t => gainZero F t 0 / rho F t 0) (𝓝[<] T) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => C * (rho F t 0)⁻¹) ?_ ?_
    · filter_upwards [eventually_before hT,hr.eventually (eventually_gt_atTop 0)] with t ht hp
      rw [Real.norm_eq_abs,div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr hp)]
      exact mul_le_mul_of_nonneg_right (hC _ ⟨ht.1,ht.2.le.trans hU⟩ 0) (inv_pos.mpr hp).le
    simpa only [Pi.inv_apply,mul_zero] using hr.inv_tendsto_atTop.const_mul C
  have hu := (hv.sub hg).div_const (ε^2)
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),
    hr.eventually (eventually_gt_atTop 0)] with t ht ht' hp
  rw [(zero_velocity_equation hf hU ⟨ht',ht⟩ 0).deriv]
  have hρ : rho F t 0 ≠ 0 := hp.ne'
  simp only [div_eq_mul_inv]
  field_simp
  ring

/-- Sharp rate of the negative time derivative in the concentrating case. -/
theorem Rates.loss (h : Rates T false H F) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hB : 0 ≤ B) (hf : Mild.Solution ε T U B F) (hp : 0 < F T 0 0) :
    FocusTrace.Law T (3/1484) (fun t => -deriv (fun s => F s 0 0) t) := by
  let a := F T 0 0 / ε^2
  have ha : 0 < a := by unfold a;positivity
  have hr := h.loss_ratio hT hU hB hf
  have he := hr.eventually (Ioo_mem_nhds (half_lt_self ha) (lt_add_one a))
  refine h.density.transfer (D := 0) (half_pos ha) (add_pos ha zero_lt_one) ?_
  filter_upwards [he,h.density.tendsto.eventually (eventually_gt_atTop 0)] with t ht hρ
  rw [sub_zero,add_zero]
  exact ⟨(le_div_iff₀ hρ).mp ht.1.le,(div_le_iff₀ hρ).mp ht.2.le⟩

/-- The central time increment has sharp exponent 1481/1484. -/
theorem Rates.cusp (h : Rates T false H F) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hB : 0 ≤ B) (hf : Mild.Solution ε T U B F) (hp : 0 < F T 0 0) :
    FocusTrace.Cusp T (1481/1484) (fun s => F s 0 0) := by
  rw [show (1481:ℝ)/1484 = 1-3/1484 by norm_num]
  exact (h.loss hε hT hU hB hf hp).increment (by norm_num) (at_zero hf hU)
    (fun t ht => (zero_velocity_equation hf hU ht 0).differentiableAt.differentiableWithinAt) hT

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
