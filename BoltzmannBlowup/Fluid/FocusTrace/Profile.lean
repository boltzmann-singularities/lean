module

public import BoltzmannBlowup.Fluid.FocusTrace.Velocity
public import BoltzmannBlowup.Fluid.FocusTrace.Approach

/-!
# Velocity profile of the singular time derivative

At the concentrating focus of `th:main`, the leading term of the partial
time derivative is the negative density times the trace divided by ε².
The convergence after division by the density holds as (t,x) tends to
(T,0) from below, uniformly over the entire velocity space with weight
of order q−1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace BoltzmannBlowup.Fluid.FocusTrace

open Mild Perturb

variable {ε T U B A η : ℝ} {F : Gas}

/-- Approach to the focus from interior points of the time slab. -/
def before (T : ℝ) : Filter (ℝ × Vel) := 𝓝[Ioo 0 T ×ˢ univ] (T,0)

/-- Convergence of the partial time derivative divided by the density,
in a weighted uniform norm in velocity. -/
def LossProfile (ε T : ℝ) (F : Gas) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ z in before T, ∀ v, speedWeight v *
    |-deriv (fun s => F s z.2 v) z.1 / rho F z.1 z.2 - F T 0 v / ε^2| ≤ η

/-- Restriction of the space-time limit to the central line. -/
theorem before_centre (hT : 0 < T) : Tendsto (fun t => (t,(0:Vel))) (𝓝[<] T) (before T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (by fun_prop : Continuous (fun t : ℝ => (t,(0:Vel)))).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
    with t ht ht' using ⟨⟨ht',ht⟩,trivial⟩

private theorem continuity_uniform (hT : 0 ≤ T) (hU : T ≤ U)
    (hf : Solution ε T U B F) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ z in before T, ∀ v, speedWeight v * |F z.1 z.2 v - F T 0 v| ≤ η := by
  let R := 4*B/η
  let K := Icc 0 U ×ˢ closedBall (0:Vel) 1 ×ˢ closedBall (0:Vel) R
  let W := fun p : ℝ × Phase => speedWeight p.2.2 * F p.1 p.2.1 p.2.2
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hW : ContinuousOn W K := by
    refine ContinuousOn.mul ?_ (hf.continuous.mono (fun _ h => ⟨h.1,trivial⟩))
    apply Continuous.continuousOn
    exact (show Continuous (fun p : ℝ × Phase => bracket p.2.2) by unfold bracket; fun_prop).rpow_const
      fun p => Or.inl (bracket_pos _).ne'
  obtain ⟨r,hr,hu⟩ := uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hW) η hη
  unfold before
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (T,(0:Vel)) (lt_min hr zero_lt_one))] with z hz hz' v
  have ht : z.1 ∈ Icc 0 U := ⟨hz.1.1.le,hz.1.2.le.trans hU⟩
  have ht' : T ∈ Icc 0 U := ⟨hT,hU⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff,lt_min_iff,lt_min_iff] at hz'
  by_cases hv : ‖v‖ ≤ R
  · have hv' : v ∈ closedBall (0:Vel) R := by simpa using hv
    have hd : dist (z.1,z.2,v) (T,(0:Vel),v) < r := by
      rw [Prod.dist_eq,Prod.dist_eq,dist_self]
      exact max_lt hz'.1.1 (max_lt hz'.2.1 hr)
    have he := hu (z.1,z.2,v) ⟨ht,mem_closedBall.mpr hz'.2.2.le,hv'⟩
      (T,0,v) ⟨ht',mem_closedBall_self zero_le_one,hv'⟩ hd
    simpa only [W,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (speedWeight_pos _)] using he.le
  · have hR : 4*B/η ≤ bracket v := (not_le.mp hv).le.trans (Pulse.norm_le_bracket _)
    have hu : 4*B * (bracket v)⁻¹ ≤ η := by
      rw [← div_eq_mul_inv,div_le_iff₀ (bracket_pos _),mul_comm η]
      exact (div_le_iff₀ hη).mp hR
    rw [← abs_of_pos (speedWeight_pos v),← abs_mul,mul_sub]
    refine (abs_sub _ _).trans ((add_le_add (solution_tail hf hB ht z.2 v)
      (solution_tail hf hB ht' 0 v)).trans ?_)
    linarith only [hu]

/-- The time derivative of the classical solution has a weighted
asymptotic profile, with no restriction on the relative speeds of
spatial and temporal approach to the focus. -/
theorem Observed.uniform_loss (h : Observed T false F) (hε : 0 < ε) (hT : 0 ≤ T)
    (hU : T ≤ U) (hf : Solution ε T U B F) (hb : SpatialBound ε T U B A F)
    (he : ClassicalSolution ε T F) (hp : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ F t x v) :
    LossProfile ε T F := by
  have hl : before T ≤ approach T :=
    nhdsWithin_mono _ (fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Or.inl hz.1.2.ne⟩)
  have hr := (h.density_diverges hT hU hf hp).mono_left hl
  obtain ⟨C,hC,hb'⟩ := partial_estimate hε hU hf hb he
  intro η hη
  have hi := hr.eventually (eventually_gt_atTop (C/(η/2)))
  have hs : ∀ᶠ z in before T, z.1 ∈ Ioo 0 T := by
    unfold before
    filter_upwards [self_mem_nhdsWithin] with _ hz using hz.1
  filter_upwards [hi,hs,continuity_uniform hT hU hf hb.pos.le
    (by positivity : 0 < η/2*ε^2)] with z hz ht hu v
  change C/(η/2) < rho F z.1 z.2 at hz
  have hrho := lt_trans (by positivity) hz
  have hw := speedWeight_pos v
  have h₁ : speedWeight v * |-deriv (fun s => F s z.2 v) z.1 / rho F z.1 z.2 -
      F z.1 z.2 v / ε^2| ≤ η/2 := by
    rw [div_sub' hrho.ne',mul_comm (rho F z.1 z.2),abs_div,abs_of_pos hrho,← mul_div_assoc,div_le_iff₀ hrho]
    refine (hb' z.1 ht z.2 v).trans ?_
    rw [mul_comm]
    exact ((div_lt_iff₀ (half_pos hη)).mp hz).le
  have h₂ : speedWeight v * |F z.1 z.2 v / ε^2 - F T 0 v / ε^2| ≤ η/2 := by
    rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hε),← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hε)]
    exact hu v
  have h₃ := mul_le_mul_of_nonneg_left (abs_sub_le
    (-deriv (fun s => F s z.2 v) z.1 / rho F z.1 z.2) (F z.1 z.2 v / ε^2) (F T 0 v / ε^2)) hw.le
  rw [mul_add] at h₃
  exact h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves η))

end BoltzmannBlowup.Fluid.FocusTrace
