module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Terminal

/-!
# The finite side of the Gaussian central moment threshold

In `eq:pulse`, below the first transition order uniform convergence
extends the moment continuously, with a strictly positive terminal
value. This includes the bounded density branch.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

private theorem joint_continuous (hk : (S.P n).K₀ ≤ speed n) (hm : 0 ≤ m)
    (ε T d : ℝ) :
    Continuous (Function.uncurry (fun τ => weighted m (shell ε T S d n) (T-τ))) := by
  let X := fun q : ℝ × Vel => (freeX ε (-(T-q.1)) 0 q.2,q.2)
  have hx : Continuous X := by unfold X freeX; fun_prop
  have h := (shell_smooth hk ε T d 0).continuous.comp hx
  have hw : Continuous (fun q : ℝ × Vel => ‖q.2‖^m) :=
    continuous_snd.norm.rpow_const (fun _ => Or.inr hm)
  refine (hw.mul h).congr ?_
  intro q
  change ‖q.2‖^m * shell ε T S d n 0 _ _ = ‖q.2‖^m * shell ε T S d n _ 0 _
  rw [shell,shell,Data.chart_free ε T n (T-q.1)]

/-- The contribution from a fixed velocity shell is continuous through the focus. -/
theorem term_continuous (hk : (S.P n).K₀ ≤ speed n) (hε : 0 < ε) (hm : 0 ≤ m)
    (T d : ℝ) : Continuous (fun τ => terms ε T S d m τ n) := by
  have hc := joint_continuous hk hm ε T d
  have hs := isCompact_closedBall (0:Vel) (4 * velocity ε n)
  refine (continuous_parametric_integral_of_continuous (μ := volume) hc hs).congr ?_
  intro τ
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => ?_)
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  exact not_ne_iff.mp fun h => hv (shell_velocity_support hε hk (right_ne_zero_of_mul h)).2

/-- Negative growth gives a continuous moment on the entire time line
and a strictly positive finite limit at the focus. -/
theorem continuous_limit (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m)
    (hg : growth d m < 0) (T : ℝ) :
    (∀ t, Integrable (weighted m (series ε T S d N) t)) ∧
    Continuous (moment m (series ε T S d N)) ∧ 0 < moment m (series ε T S d N) T := by
  obtain ⟨C,_,hu⟩ := scaled_upper hN hε hm T
  let f := fun i τ => terms ε T S d m τ (N+i)
  have hs := (summable_tail hg N).mul_left C
  have hp (i : ℕ) (τ : ℝ) : 0 ≤ f i τ := by
    rw [show f i τ = _ from (integral_sample hε T S d m τ (N+i)).symm]
    exact integral_nonneg (sample_nonneg hN hε (Nat.le_add_right N i) T m τ)
  have hb (i : ℕ) (τ : ℝ) : ‖f i τ‖ ≤ C * sc (N+i) (growth d m) := by
    rw [Real.norm_of_nonneg (hp i τ)]
    simpa only [one_mul,mul_one] using hu (Nat.le_add_right N i) (τ := τ)
      zero_le_one zero_le_one (fun w => by rw [one_mul];exact center_le_one _ _ w)
  have hsum (τ : ℝ) : Summable (fun i => f i τ) :=
    hs.of_norm_bounded (fun i => hb i τ)
  have hi := fun τ => integrate hN hε hm (T := T) (τ := τ) (hsum τ)
  have ht (t : ℝ) : Integrable (weighted m (series ε T S d N) t) := by
    simpa only [sub_sub_cancel] using (hi (T-t)).1
  refine ⟨ht,?_,?_⟩
  · have hcont : Continuous (fun τ => ∑' i, f i τ) :=
      continuous_tsum (fun i => term_continuous (hN.valid i) hε hm T d) hs hb
    refine (hcont.comp (show Continuous (fun t => T-t) by fun_prop)).congr ?_
    intro t
    simpa only [Function.comp_apply,f,sub_sub_cancel] using (hi (T-t)).2.tsum_eq
  · obtain ⟨c,hc,hl⟩ := terminal_floor hN hε hm T
    have he := (hi 0).2.tsum_eq
    rw [sub_zero] at he
    rw [← he]
    exact (mul_pos hc (sc_pos _ _)).trans_le
      ((hl _ (Nat.le_add_right N 0)).trans
        ((hsum 0).le_tsum 0 (fun i _ => hp i 0)))

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
