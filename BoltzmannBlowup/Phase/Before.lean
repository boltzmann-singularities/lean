module

public import BoltzmannBlowup.Conservation.Continuation
public import BoltzmannBlowup.Data.Sobolev
public import BoltzmannBlowup.Mild.Continuity
public import BoltzmannBlowup.Phase.Continuity
public import BoltzmannBlowup.Phase.SquareResidue
public import BoltzmannBlowup.Phase.Time
public import BoltzmannBlowup.Regularity.PhaseResidue

/-!
# Critical phase regularity before the focus

Theorem 1 (`theo:main`), §2.5. The nonlinear contribution in moving
coordinates has square-integrable difference bounds through the ceiling
of the initial exponent. Adding the fixed datum at the exact exponent
and using the free shear gives `IsMildFixedPoint.sobolev_before`.
The proof uses differences and Plancherel directly on each closed time
slab. In particular it requires no rounding up of the datum's exponent.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannBlowup

variable {k : Kernel} {d T : ℝ} {f : Gas}

/-- A continuous curve on every closed initial slab before time one
is continuous on the half-open time interval. -/
theorem PhaseContinuousOn.of_Icc {s : ℝ} {F : ℝ → Vel × Vel → ℝ}
    (h : ∀ T < (1 : ℝ), PhaseContinuousOn s F (Icc 0 T)) :
    PhaseContinuousOn s F (Ico 0 1) := by
  refine ⟨fun t ht => (h t ht.2).1 t ⟨ht.1, le_rfl⟩, ?_⟩
  intro t ht
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  apply ((h T hT).2 t ⟨ht.1, htT.le⟩).mono_left
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)] with u hu huT
  exact ⟨hu.1, le_of_lt huT⟩

open Regular in
/-- The phase norm is continuous up to each fixed pre-focus time. -/
theorem IsMildFixedPoint.sobolev_slab (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (hT : T < 1) :
    PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Icc 0 T) := by
  have hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      (Icc 0 2 ×ˢ univ) := (hf.continuousOn hd hs).mono fun _ h => h.1
  have hdata := datum_phase_sobolev k d
  have hdm := ((datum_analytic k d).contDiff (n := ∞)).continuous.measurable
  obtain ⟨hjoint, hsm⟩ := residue_frechet_smooth hf hc hT
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (residue k d f t) (volume.prod volume) := by
    have hmass := (hf.integrals hd hs (show t ∈ Icc (0 : ℝ) 2 from
      ⟨ht.1, ht.2.trans (by linarith)⟩)).1
    exact ((measurePreserving_flight_shear t).integrable_comp_of_integrable hmass).sub hdata.1
  have hs₀ : 0 ≤ sobolevIndex k := by linarith [(sobolev_index_bounds k).1]
  have hr := phase_continuous_of_differences hs₀ (Nat.le_ceil _)
    hi hsm hjoint (residue_squareBound hd hf hc hT 0 (Nat.zero_le _))
    (residue_squareBound hd hf hc hT _ le_rfl)
  have hm (u : ℝ) (hu : u ∈ Icc 0 T) := (hsm u hu).continuous.measurable
  have h := (hr.add_const hdata hm hdm).shear hs₀ fun u hu => (hm u hu).add hdm
  simpa only [Pi.add_apply, residue, sub_add_cancel, moving] using h

/-- Sobolev clause of Theorem 1 for the same solution as in (1.3). -/
theorem IsMildFixedPoint.sobolev_before (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Ico 0 1) :=
  PhaseContinuousOn.of_Icc fun _ hT => hf.sobolev_slab hd hs hT

end BoltzmannBlowup
