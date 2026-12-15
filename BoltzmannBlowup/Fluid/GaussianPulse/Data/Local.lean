module

public import BoltzmannBlowup.Fluid.GaussianPulse.Transport
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Smooth
public import BoltzmannBlowup.Fluid.PhasePulse.Main

/-!
# Local equality of the finite and infinite Gaussian sums

For (3.4), `eq:pulse`, the velocity annuli escape every bounded
set. The upper cutoffs therefore give exact local phase derivatives
of the series once enough shells have been included.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

/-- The chart is invariant under free transport. -/
theorem chart_free (ε T : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) :
    chart ε T n t x v = chart ε T n 0 (freeX ε (-t) x v) v := by
  simp only [chart,Y,freeX,sub_zero,add_assoc,← add_smul,← add_div,neg_add_eq_sub]

/-- Every packet in the tail is evaluated above its threshold. -/
def Valid (S : Packets) (N : ℕ) : Prop := ∀ k : ℕ, (S.P (N+k)).K₀ ≤ speed (N+k)

/-- One lower index suffices for every upper truncation. -/
theorem eventually_valid (S : Packets) : ∀ᶠ N in atTop, Valid S N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (GaussianPulse.admissible S)
  exact eventually_atTop.mpr ⟨k,fun N hN j => hk _ (hN.trans (Nat.le_add_right N j))⟩

/-- A finite segment evaluated at one phase point. -/
theorem segment_apply (ε T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) (t : ℝ) (x v : Vel) :
    segment ε T S d N J t x v =
      ∑ k ∈ Finset.range J, shell ε T S d (N+k) t x v := by
  simp only [segment,Finset.sum_apply]

/-- Local finiteness is in velocity. The Gaussian need not vanish outside
a compact set in position for this argument. -/
theorem eventually_segment (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N : ℕ)
    (R : ℝ) : ∀ᶠ J in atTop, ∀ t x v, ‖v‖ ≤ R →
      segment ε T S d N J t x v = series ε T S d N t x v := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((GaussianPulse.admissible S).and
    ((velocity_top hε).eventually (eventually_gt_atTop (2*R))))
  filter_upwards [eventually_ge_atTop k] with J hJ t x v hv
  rw [segment_apply]
  refine (tsum_eq_sum (f := fun j => shell ε T S d (N+j) t x v)
    (s := Finset.range J) ?_).symm
  intro j hj
  rw [Finset.mem_range] at hj
  by_contra hn
  obtain ⟨ha,hu⟩ := hk (N+j) (by omega)
  linarith only [hv,hu,(shell_velocity_support hε ha hn).1]

/-- The phase slices agree locally for sufficiently large truncations.
The lower cutoff and the phase point are fixed here. -/
theorem eventually_segment_phase (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N : ℕ)
    (t : ℝ) (p : Phase) : ∀ᶠ J in atTop, Function.uncurry (segment ε T S d N J t)
      =ᶠ[𝓝 p] Function.uncurry (series ε T S d N t) := by
  filter_upwards [eventually_segment hε T S d N (‖p.2‖+1)] with J hJ
  filter_upwards [(continuous_snd.norm.tendsto p).eventually
    (gt_mem_nhds (by linarith : ‖p.2‖ < ‖p.2‖+1))] with q hq
  exact hJ t q.1 q.2 hq.le

private theorem uncurry_segment (ε T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) (t : ℝ) :
    Function.uncurry (segment ε T S d N J t) = fun p =>
      ∑ k ∈ Finset.range J, Function.uncurry (shell ε T S d (N+k) t) p :=
  funext fun _ => segment_apply ..

/-- Smoothness of every finite sum. -/
theorem Valid.segment_smooth (hn : Valid S N) (ε T d : ℝ) (J : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (segment ε T S d N J t)) := by
  rw [uncurry_segment]
  exact ContDiff.sum (f := fun k => Function.uncurry (shell ε T S d (N+k) t))
    (s := Finset.range J) (fun k _ => shell_smooth (hn k) ε T d t)

/-- Local finiteness gives phase smoothness of the incoming series. -/
theorem Valid.series_smooth (hn : Valid S N) (hε : 0 < ε) (T d t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (series ε T S d N t)) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  obtain ⟨J,hJ⟩ := (eventually_segment_phase hε T S d N t p).exists
  exact (hn.segment_smooth ε T d J t).contDiffAt.congr_of_eventuallyEq hJ.symm

/-- The full phase gradient is eventually unchanged at any fixed point. -/
theorem eventually_segment_gradient (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ)
    (N : ℕ) (t : ℝ) (x v : Vel) : ∀ᶠ J in atTop,
    PhasePulse.gradient (segment ε T S d N J) t x v =
      PhasePulse.gradient (series ε T S d N) t x v := by
  filter_upwards [eventually_segment_phase hε T S d N t (x,v)] with J hJ
  unfold PhasePulse.gradient
  rw [hJ.fderiv_eq]

/-- Differentiate the finite sum in all six variables. -/
theorem Valid.segment_gradient (hn : Valid S N) (ε T d : ℝ) (J : ℕ) (t : ℝ) (x v : Vel) :
    |PhasePulse.gradient (segment ε T S d N J) t x v| ≤
      ∑ k ∈ Finset.range J, |PhasePulse.derivative (shell ε T S d (N+k)) t x v| := by
  rw [abs_of_nonneg (show 0 ≤ PhasePulse.gradient (segment ε T S d N J) t x v
    from Real.sqrt_nonneg _)]
  refine (PhasePulse.gradient_le_derivative ..).trans ?_
  let F k := Function.uncurry (shell ε T S d (N+k) t)
  have h (k : ℕ) : DifferentiableAt ℝ (F k) (x,v) :=
    (shell_smooth (hn k) ε T d t).differentiable (by simp) _
  simp only [PhasePulse.derivative,uncurry_segment,abs_norm]
  rw [fderiv_fun_sum (A := F) (fun k _ => h k)]
  exact norm_sum_le _ _

end Data

end BoltzmannBlowup.Fluid.GaussianPulse
