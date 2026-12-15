module

public import BoltzmannBlowup.Fluid.Pulse.Phase

/-!
# Superposition, positivity and local finiteness

For `eq:pulse`, the series is locally finite in velocity at every time.
Before T it is also locally finite in position, uniformly in velocity.
Consequently the phase derivatives, and the spatial derivatives of the
moments, can be calculated using long enough finite partial sums.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {N J : ℕ} {ε T d t : ℝ}

/-- Every shell starting from N meets the diagonal low-order requirements. -/
def ReadyFrom (S : Packets) (N : ℕ) : Prop := ∀ n ≥ N, Ready S n

/-- This holds for every sufficiently large cutoff. -/
theorem Packets.ready_from (S : Packets) : ∀ᶠ N in atTop, ReadyFrom S N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp S.eventually_ready
  exact eventually_atTop.mpr ⟨k,fun _ hn _ hm => hk _ (hn.trans hm)⟩

/-- Any index included in a partial sum is admissible. -/
theorem ReadyFrom.add (hN : ReadyFrom S N) (k : ℕ) : Ready S (N+k) :=
  hN _ (Nat.le_add_right _ _)

/-- Sum of the first J shells starting at N. -/
def cut (ε T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) : Gas := fun t x v =>
  ∑ k ∈ Finset.range J, cell ε T S d (N+k) t x v

/-- The incoming pulse at fixed ε and lower cutoff N. -/
def pulse (ε T : ℝ) (S : Packets) (d : ℝ) (N : ℕ) : Gas := fun t x v =>
  ∑' k, cell ε T S d (N+k) t x v

/-- The finite sum is stationary in transported coordinates. -/
theorem cut_free (ε T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) (t : ℝ) (x v : Vel) :
    cut ε T S d N J t x v = cut ε T S d N J 0 (freeX ε (-t) x v) v :=
  Finset.sum_congr rfl fun _ _ => cell_free _ _ _ _ _ _ _ _

/-- The full sum is stationary in transported coordinates. -/
theorem pulse_free (ε T : ℝ) (S : Packets) (d : ℝ) (N : ℕ) (t : ℝ) (x v : Vel) :
    pulse ε T S d N t x v = pulse ε T S d N 0 (freeX ε (-t) x v) v :=
  tsum_congr fun _ => cell_free _ _ _ _ _ _ _ _

/-- Compact support of every truncated phase slice. -/
theorem cut_compact (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) (t : ℝ) :
    HasCompactSupport (Function.uncurry (cut ε T S d N J t)) := by
  have h := HasCompactSupport.finset_sum (s := Finset.range J)
    (f := fun k => Function.uncurry (cell ε T S d (N+k) t)) (fun k _ => cell_compact hε _ _ _ _ _)
  convert h using 1
  funext p
  simp only [Finset.sum_apply, Function.uncurry, cut]

/-- Smooth phase slices for the finite sums. -/
theorem ReadyFrom.cut_smooth (hN : ReadyFrom S N) (ε T d : ℝ) (J : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (cut ε T S d N J t)) :=
  ContDiff.sum (f := fun k => Function.uncurry (cell ε T S d (N+k) t))
    (s := Finset.range J) fun k _ => (hN.add k).cell_smooth _ _ _ _

/-- The finite sum can be differentiated one shell at a time. -/
theorem ReadyFrom.dx_cut (hN : ReadyFrom S N) (ε T d : ℝ) (J : ℕ) (i : Fin 3)
    (t : ℝ) (x v : Vel) :
    dx (cut ε T S d N J) i t x v =
      ∑ k ∈ Finset.range J, dx (cell ε T S d (N+k)) i t x v := by
  have h (k : ℕ) : DifferentiableAt ℝ (fun y => cell ε T S d (N+k) t y v) x :=
    (((hN.add k).cell_smooth ε T d t).comp
      (show ContDiff ℝ ∞ (fun y : Vel => (y,v)) by fun_prop)).differentiable (by simp) x
  unfold dx cut
  rw [fderiv_fun_sum (A := fun k y => cell ε T S d (N+k) t y v) (fun k _ => h k)]
  exact sum_apply _ _ _

/-- Long enough sums stabilise uniformly for bounded velocities. -/
theorem eventually_cut_velocity (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N : ℕ)
    (R : ℝ) : ∀ᶠ J in atTop, ∀ t x v, ‖v‖ ≤ R →
      cut ε T S d N J t x v = pulse ε T S d N t x v := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_no_velocity hε T R)
  filter_upwards [eventually_ge_atTop k] with J hJ t x v hv
  refine (tsum_eq_sum (f := fun j => cell ε T S d (N+j) t x v)
    (s := Finset.range J) ?_).symm
  intro j hj
  rw [Finset.mem_range] at hj
  exact not_ne_iff.mp fun ha => hk (N+j) (by omega) t x v hv (active_of_cell ha)

/-- Local equality of the phase functions. This gives the untruncated
derivatives by differentiating a finite sum. -/
theorem eventually_cut_phase (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N : ℕ)
    (t : ℝ) (p : Phase) : ∀ᶠ J in atTop, Function.uncurry (cut ε T S d N J t)
      =ᶠ[𝓝 p] Function.uncurry (pulse ε T S d N t) := by
  filter_upwards [eventually_cut_velocity hε T S d N (‖p.2‖+1)] with J hJ
  filter_upwards [(continuous_snd.norm.tendsto p).eventually
    (gt_mem_nhds (by linarith : ‖p.2‖ < ‖p.2‖+1))] with q hq
  exact hJ t q.1 q.2 hq.le

/-- Smoothness of the full pulse at every time. -/
theorem ReadyFrom.pulse_smooth (hN : ReadyFrom S N) (hε : 0 < ε) (T d t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (pulse ε T S d N t)) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  obtain ⟨J,hJ⟩ := (eventually_cut_phase hε T S d N t p).exists
  exact (hN.cut_smooth ε T d J t).contDiffAt.congr_of_eventuallyEq hJ.symm

/-- At fixed time before T the phase functions stabilise locally in x
simultaneously for all velocities. -/
theorem eventually_cut_position (hε : 0 < ε) (ht : t < T) (S : Packets) (d : ℝ)
    (N : ℕ) (x : Vel) :
    ∀ᶠ J in atTop, cut ε T S d N J t =ᶠ[𝓝 x] pulse ε T S d N t := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_no_position hε ht (‖x‖+1))
  filter_upwards [eventually_ge_atTop k] with J hJ
  filter_upwards [(continuous_norm.tendsto x).eventually
    (gt_mem_nhds (by linarith : ‖x‖ < ‖x‖+1))] with y hy
  funext v
  refine (tsum_eq_sum (f := fun j => cell ε T S d (N+j) t y v)
    (s := Finset.range J) ?_).symm
  intro j hj
  rw [Finset.mem_range] at hj
  exact not_ne_iff.mp fun ha => hk (N+j) (by omega) y v hy.le (active_of_cell ha)

/-- Local support of the full series before T is bounded in velocity. -/
theorem pulse_velocity (hε : 0 < ε) (ht : t < T) (S : Packets) (d : ℝ)
    (N : ℕ) (R : ℝ) : ∃ L : ℝ, ∀ x v : Vel, ‖x‖ ≤ R → L ≤ ‖v‖ →
      pulse ε T S d N t x v = 0 := by
  refine ⟨(8+R)/((T-t)/ε)+1, fun x v hx hv => ?_⟩
  have h (k : ℕ) : cell ε T S d (N+k) t x v = 0 := by
    by_contra ha
    linarith only [hv, (active_of_cell ha).local_velocity hε ht hx]
  simp only [pulse, h, tsum_zero]

/-- The finite pulses are pointwise nonnegative. -/
theorem ReadyFrom.cut_nonneg (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    (J : ℕ) (t : ℝ) (x v : Vel) : 0 ≤ cut ε T S d N J t x v :=
  Finset.sum_nonneg fun k _ => (hN.add k).cell_nonneg hε hd _ _ _ _

/-- The full pulse is pointwise nonnegative. -/
theorem ReadyFrom.pulse_nonneg (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    (t : ℝ) (x v : Vel) : 0 ≤ pulse ε T S d N t x v :=
  tsum_nonneg fun k => (hN.add k).cell_nonneg hε hd _ _ _ _

/-- Increasing a truncation can only increase the pulse. -/
theorem ReadyFrom.cut_mono (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    {I J : ℕ} (h : I ≤ J) (t : ℝ) (x v : Vel) :
    cut ε T S d N I t x v ≤ cut ε T S d N J t x v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun k _ _ => (hN.add k).cell_nonneg hε hd _ _ _ _

/-- Every finite pulse lies below the full sum. -/
theorem ReadyFrom.cut_le (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    (J : ℕ) (t : ℝ) (x v : Vel) : cut ε T S d N J t x v ≤ pulse ε T S d N t x v := by
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop J).and
    (eventually_cut_velocity hε T S d N ‖v‖)).exists
  rw [← h t x v le_rfl]
  exact hN.cut_mono hε T hd hj t x v

end BoltzmannBlowup.Fluid.Pulse
