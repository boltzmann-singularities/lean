module

public import BoltzmannBlowup.Fluid.Pulse.SingleMoments
public import BoltzmannBlowup.Fluid.Pulse.Superposition

/-!
# Local sums of the free moments

These equalities justify the termwise velocity integration in
`eq:free` and the spatial differentiation of the density in
`sec:conclude`. Local velocity support allows the stabilising upper
cutoff to be chosen independently of the velocity of integration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t : ℝ} {S : Packets} {N n : ℕ}

/-- Velocity observables against a single shell are integrable. -/
theorem Ready.cell_integrable (hn : Ready S n) (hε : 0 < ε)
    (T d t : ℝ) (x : Vel) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vel → E} (hg : Continuous g) :
    Integrable (fun v => cell ε T S d n t x v • g v) := by
  have hc := (hn.cell_smooth ε T d t).continuous.comp
    (show Continuous (fun v : Vel => (x,v)) by fun_prop)
  change Continuous (fun v => cell ε T S d n t x v) at hc
  apply (hc.smul hg).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0:Vel) (4 * velScale ε n)) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have he : cell ε T S d n t x v = 0 := by
    by_contra h
    exact hv ((active_of_cell h).speed hε).2
  change cell ε T S d n t x v • g v = 0
  rw [he, zero_smul]

/-- In particular each shell has an integrable density. -/
theorem Ready.cell_mass (hn : Ready S n) (hε : 0 < ε)
    (T d t : ℝ) (x : Vel) : Integrable (cell ε T S d n t x) := by
  simpa only [smul_eq_mul, mul_one] using
    hn.cell_integrable hε T d t x (g := fun _ => (1:ℝ)) continuous_const

/-- Density of a finite sum. -/
theorem ReadyFrom.rho_cut (hN : ReadyFrom S N) (hε : 0 < ε)
    (T d : ℝ) (J : ℕ) (t : ℝ) (x : Vel) :
    rho (cut ε T S d N J) t x =
      ∑ k ∈ Finset.range J, rho (cell ε T S d (N+k)) t x :=
  integral_finsetSum _ (f := fun k => cell ε T S d (N+k) t x)
    fun k _ => (hN.add k).cell_mass hε _ _ _ _

/-- Current of a finite sum as an equality of fields. -/
theorem ReadyFrom.current_cut (hN : ReadyFrom S N) (hε : 0 < ε)
    (T d : ℝ) (J : ℕ) (t : ℝ) :
    current ε (cut ε T S d N J) t =
      ∑ k ∈ Finset.range J, current ε (cell ε T S d (N+k)) t := by
  funext x
  rw [Finset.sum_apply]
  have hi (k : ℕ) : Integrable (fun v => cell ε T S d (N+k) t x v • v) :=
    (hN.add k).cell_integrable hε _ _ _ _ continuous_id
  simp only [current, cut, Finset.sum_smul]
  rw [integral_finsetSum _ (fun k _ => hi k), Finset.smul_sum]

/-- Long density sums agree with the full density near a given point. -/
theorem eventually_rho_cut (hε : 0 < ε) (ht : t < T) (S : Packets) (d : ℝ)
    (N : ℕ) (x : Vel) : ∀ᶠ J in atTop,
      rho (cut ε T S d N J) t =ᶠ[𝓝 x] rho (pulse ε T S d N) t := by
  filter_upwards [eventually_cut_position hε ht S d N x] with J hJ
  filter_upwards [hJ] with y hy
  rw [rho, rho, hy]

/-- Long current sums agree with the full current near a given point. -/
theorem eventually_current_cut (hε : 0 < ε) (ht : t < T) (S : Packets) (d : ℝ)
    (N : ℕ) (x : Vel) : ∀ᶠ J in atTop,
      current ε (cut ε T S d N J) t =ᶠ[𝓝 x] current ε (pulse ε T S d N) t := by
  filter_upwards [eventually_cut_position hε ht S d N x] with J hJ
  filter_upwards [hJ] with y hy
  rw [current, current, hy]

/-- Smoothness of the density of a finite sum. -/
theorem ReadyFrom.rho_cut_smooth (hN : ReadyFrom S N) (hε : 0 < ε)
    (T d : ℝ) (J : ℕ) (t : ℝ) : ContDiff ℝ ∞ (rho (cut ε T S d N J) t) := by
  rw [funext (hN.rho_cut hε T d J t)]
  exact ContDiff.sum (f := fun k => rho (cell ε T S d (N+k)) t)
    fun k _ => (hN.add k).rho_cell_smooth hε _ _ _

/-- Smoothness of the density of the complete pulse before T. -/
theorem ReadyFrom.rho_pulse_smooth (hN : ReadyFrom S N) (hε : 0 < ε)
    (d : ℝ) (ht : t < T) : ContDiff ℝ ∞ (rho (pulse ε T S d N) t) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨J,hJ⟩ := (eventually_rho_cut hε ht S d N x).exists
  exact (hN.rho_cut_smooth hε T d J t).contDiffAt.congr_of_eventuallyEq hJ.symm

end BoltzmannBlowup.Fluid.Pulse
