module

public import BoltzmannBlowup.Fluid.Pulse.DensitySlope

/-!
# Critical L³ norm for the density derivative

The global L³ norm gives a summable majorant. On a fixed ball the norm
of each shell also vanishes near the focusing time. These are the two
parts of the density-gradient estimate in `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {n : ℕ} {ε T t R : ℝ}

/-- Integrable cube of the angular decay factor. -/
theorem angular_mem : MemLp (fun y : Vel => bracket y ^ (-(2:ℝ))) 3 volume :=
  memLp_power (by norm_num)

/-- L³ estimate at arbitrary spatial scale. -/
theorem critical_norm {A r : ℝ} {f : Vel → ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hc : Continuous f)
    (hf : ∀ x, ‖f x‖ ≤ A * r * bracket (r • x) ^ (-(2:ℝ))) :
    MemLp f 3 volume ∧ (eLpNorm f 3 volume).toReal ≤
      A * (eLpNorm (fun y : Vel => bracket y ^ (-(2:ℝ))) 3 volume).toReal := by
  obtain ⟨hm,hu⟩ := lp_comparison (mul_nonneg hA hr.le) hc (memLp_dilate angular_mem hr) hf
  refine ⟨hm,hu.trans_eq ?_⟩
  rw [real_eLpNorm_dilate angular_mem hr, ENNReal.toReal_ofNat,
    show -(3:ℝ)/3 = -1 by norm_num,Real.rpow_neg_one, mul_assoc, mul_inv_cancel_left₀ hr.ne']

/-- Localised measure for the interior gradient calculation. -/
def inside (R : ℝ) : Measure Vel := volume.restrict (Metric.ball 0 R)

/-- Local L³ cost of a single rescaled shell. -/
def densityCost (ε T : ℝ) (S : Packets) (i : Fin 3) (R t : ℝ) (n : ℕ) :=
  (eLpNorm (rescaledDensityDerivative T (cell ε T S (densityPower true) n) i t)
    3 (inside R)).toReal

/-- Uniform geometric bound for the normalised gradients, on any spatial ball. -/
theorem densityCost_rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Packets} {n}, Ready S n →
    ∀ {ε T t}, 0 < ε → t < T → ∀ i R,
      MemLp (rescaledDensityDerivative T (cell ε T S (densityPower true) n) i t) 3 (inside R) ∧
      densityCost ε T S i R t n ≤ C * rate n := by
  obtain ⟨C,hC,h⟩ := density_derivative_rate
  refine ⟨C * (eLpNorm (fun y : Vel => bracket y ^ (-(2:ℝ))) 3 volume).toReal,
    by positivity,fun {S n} hn {ε T t} hε ht i R => ?_⟩
  have hc := density_derivative_continuous (hn.rho_cell_smooth hε T (densityPower true) t) T i
  obtain ⟨hm,hu⟩ := critical_norm (mul_nonneg hC.le (rate_pos n).le) (densityScale_pos ht n)
    hc (h hn hε ht i)
  refine ⟨hm.restrict _,?_⟩
  refine (ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans ?_
  exact hu.trans_eq (mul_right_comm _ _ _)

/-- Local cost on a fixed shell tends to zero because of the factor from
differentiating the shrinking argument. -/
theorem Ready.densityCost_small (hn : Ready S n) (hε : 0 < ε)
    (T : ℝ) (i : Fin 3) (R : ℝ) :
    Tendsto (fun t => densityCost ε T S i R t n) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := density_derivative_rate
  have hm : MemLp (fun _ : Vel => (1:ℝ)) 3 (inside R) := by
    have : IsFiniteMeasure (inside R) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact memLp_const _
  let K := (eLpNorm (fun _ : Vel => (1:ℝ)) 3 (inside R)).toReal
  have ht := ((densityScale_zero T n).const_mul (C * rate n)).mul_const K
  rw [mul_zero,zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < T at ht
  have hc := density_derivative_continuous (hn.rho_cell_smooth hε T (densityPower true) t) T i
  have hr := densityScale_pos ht n
  have ha := mul_nonneg (mul_nonneg hC.le (rate_pos n).le) hr.le
  refine (lp_comparison ha hc hm ?_).2
  intro x
  refine (h hn hε ht i x).trans (mul_le_mul_of_nonneg_left ?_ ha)
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
    (one_le_bracket (densityScale T t n • x)) (by norm_num : -(2:ℝ) ≤ 0)

/-- Uniform smallness of finite sums of local density-gradient costs. -/
theorem ReadyFrom.densityCost_small {N : ℕ} (hN : ReadyFrom S N)
    (hε : 0 < ε) (T : ℝ) (i : Fin 3) (R : ℝ) : SmallSums T N (densityCost ε T S i R) := by
  obtain ⟨C,hC,h⟩ := densityCost_rate
  refine smallSums_of_summable (fun n hn => (hN n hn).densityCost_small hε T i R)
    (rate_sum.mul_left C) (fun n => mul_nonneg hC (rate_pos n).le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht n hn
  exact (h (hN n hn) hε ht i R).2

end BoltzmannBlowup.Fluid.Pulse
