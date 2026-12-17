module

public import BoltzmannSoft.Main
public import BoltzmannSoft.Mild.Classical
public import BoltzmannSoft.Comparison.Unique
public import BoltzmannSoft.Conservation.Continuation
public import BoltzmannSoft.Conservation.Vector
public import BoltzmannSoft.Data.Sobolev
public import BoltzmannSoft.Phase.Before

/-!
# Kinetic focusing for all cutoff soft potentials

`focusingStatement_holds` and `globalFocusingStatement_holds` prove
Theorem 1 (`theo:main`), including (1.1)–(1.4). The Picard limit
`focused` is an explicit witness. All conclusions concern this one
representative. The statements for a given slab and for the entire
half-line are separated to display the independence of ε₀ from the
angular kernel and, for γ > −2, from the time horizon.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoltzmannSoft

variable {k : Kernel} {d γ : ℝ} {f : Gas}

/-- Analyticity, positivity, and the endpoint Sobolev bound in (1.2). -/
theorem initialRegularity_holds (k : Kernel) (hd : 0 < d) : InitialRegularity k d :=
  ⟨datum_pos hd k, datum_analytic k d, datum_phase_sobolev k d⟩

/-- Joint smoothness gives smooth phase slices right up to the initial time. -/
theorem phase_slice_smooth
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) := by
  have hp : ContDiff ℝ ∞ (fun z : Vel × Vel => (t, z)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp (hsm.comp hp.contDiffOn fun _ _ => ⟨ht, mem_univ _⟩)

/-- The joint continuity statement on the entire time interval of construction. -/
theorem IsMildFixedPoint.continuousOn_solutionTimes (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (solutionTimes k ×ˢ univ) := by
  rcases lt_or_ge (-2) k.γ with h | h
  · rw [solutionTimes_eq_Ici h]
    exact hf.continuousOn_future hd hs h
  · rw [solutionTimes_eq_Icc h]
    exact (show ContinuousOn _ _ from
      hf.continuousOn_global hd hs (L := k.T) (Or.inr le_rfl)).mono fun _ hz => hz.1

/-- Every fixed point in the small positive ball has all the properties
of Theorem 1, including the singularities (1.3) and (1.4). -/
theorem IsMildFixedPoint.focusing (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : FocusingSolution k d f := by
  have hc : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
      (Icc 0 2 ×ˢ univ) := (hf.continuousOn hd hs).mono fun _ hz => hz.1
  have hsm := Regular.regular_solution hf hc
  have hslice (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) := phase_slice_smooth hsm ht
  refine ⟨hf.initial, hf.continuousOn_solutionTimes hd hs, fun _ hT =>
    hf.conservativeMildOn_global hd hs hT, ?_, hsm, hf.sobolev_before hd hs hc,
    fun _ _ hn x v => ⟨hf.1.gain_integrable hn x v, hf.1.loss_integrable hn x v⟩,
    fun _ ht => hf.pdeWithin hd hs hsm ht,
    fun _ ht => hf.integrals_global hd hs ht.1 ht.2,
    fun _ hT _ hg => hf.unique hd hs hT hg, hf.breakdown hd hs, hf.density_diverges hd hs,
    hf.spatial_breakdown hd hs ?_, hf.sobolev_breakdown hd hs hslice⟩
  · intro t ht x v
    exact ⟨hf.pos_global hd ht.1 x v ht.2, (hf.1.le t x v).trans
      (mul_le_mul_of_nonneg_left (envelope_le_profile k t x v) (by positivity))⟩
  · intro t ht
    have hp : ContDiff ℝ ∞ (fun x : Vel => (x, (0 : Vel))) := contDiff_id.prodMk contDiff_const
    exact (hslice t ⟨ht.1.le, ht.2⟩).comp hp

/-- The explicit Picard limit has all the solution properties. -/
theorem focused_solution (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    FocusingSolution k d (focused k d) :=
  (focused_fixedPoint k hd hs).focusing hd hs

/-- Existence with fixed parameters, including all the singularity conclusions. -/
theorem finite_time_focusing (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    InitialRegularity k d ∧ ∃ f, FocusingSolution k d f :=
  ⟨initialRegularity_holds k hd, focused k d, focused_solution k hd hs⟩

/-- The threshold is positive for every allowed γ, independently of the angular density. -/
theorem amplitudeThreshold_pos (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) :
    0 < amplitudeThreshold γ T :=
  SmallData.threshold_pos (parameters hγ hneg T .isotropic)

/-- In the global range changing T does not change the threshold. -/
theorem amplitudeThreshold_global (hγ : -2 < γ) (T U : ℝ) :
    amplitudeThreshold γ T = amplitudeThreshold γ U := by
  simp only [amplitudeThreshold, lineBound, lineTimeCost, ite_eq_left hγ]

/-- The chosen interval really covers the requested terminal time. -/
theorem parameters_inTime (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) (b : AngularKernel) :
    inTime (parameters hγ hneg T b) T :=
  Or.inr (le_max_right _ _)

/-- **Theorem 1.** A single explicit positive amplitude threshold for all
measurable normalised angular kernels. -/
theorem focusingStatement_holds : FocusingStatement :=
  fun _ hγ hneg T _ => ⟨amplitudeThreshold_pos hγ hneg T,
    fun b _ hd hs => finite_time_focusing (parameters hγ hneg T b) hd hs⟩

/-- **Theorem 1, global case.** One solution on the entire half-line
whenever the potential exponent exceeds −2. -/
theorem globalFocusingStatement_holds : GlobalFocusingStatement := by
  intro γ hγ hneg
  have h : -3 < γ := by linarith
  refine ⟨amplitudeThreshold_pos h hneg 2, fun b _ hd hs => ?_⟩
  exact ⟨solutionTimes_eq_Ici (k := parameters h hneg 2 b) hγ,
    finite_time_focusing (parameters h hneg 2 b) hd hs⟩

end BoltzmannSoft
