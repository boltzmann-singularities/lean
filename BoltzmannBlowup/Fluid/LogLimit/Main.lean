module

public import BoltzmannBlowup.Fluid.LogLimit.Representative
public import BoltzmannBlowup.Fluid.LogLimit.Truncation
public import BoltzmannBlowup.Fluid.LogLimit.Continuity
public import BoltzmannBlowup.Fluid.Renormalized.FatouSlice

/-!
# The limit from the trajectory comparison

For Remark 4 (`sec:conclude`), `Approximation.log_limit` passes to a
single subsequence on the whole future half-line. The integrated log
error at time `t` is controlled by the tail cost pulled back to that
slice. Volume preservation makes the estimate uniform on bounded
time intervals. The local mass estimate and continuity at every
time then follow from the entropy bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace BoltzmannBlowup.Fluid.Global

variable {ε U : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

namespace LogLimit

variable {E : ℕ → Phase → ℝ} {K : Set Phase}

/-- On a fixed compact cylinder, all late logarithmic errors are
bounded on each slice by the sheared remainder of the cost series. -/
theorem Budget.position_bound (h : Budget ε F E) (ha : Approximation ε f a F)
    (hK : IsCompact K) (U : ℝ) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 U, ∀ᵐ z ∂(volume.prod volume).restrict K,
      |Real.log (1 + F i t z.1 z.2) - Real.log (1 + candidate F t z.1 z.2)| ≤
        remainder E i (freeX ε (-t) z.1 z.2,z.2) := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have he (r : ℝ) : ∀ᶠ i : ℕ in atTop, r ≤ (i:ℝ)+1 :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).mono
      fun _ hi => hi.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [he R,he (radius ε U R),he U] with i hi hj hu t ht
  have hs : ∀ᵐ z ∂volume.prod volume,
      Summable (fun n => E n (freeX ε (-t) z.1 z.2,z.2)) :=
    (measurePreserving_flight_shear ((-t)/ε)).quasiMeasurePreserving.ae h.summable
  filter_upwards [ae_restrict_mem hK.measurableSet,ae_restrict_of_ae hs] with z hz hs'
  have hz' : z ∈ block R R := mem_block.mpr
    ⟨(norm_fst_le z).trans (hR z hz),(norm_snd_le z).trans (hR z hz)⟩
  have ht' : |-t| ≤ U := by rw [abs_neg,abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨hx,hv⟩ := mem_block.mp (shear_mem ha.knudsen ht' hz')
  have hb := h.log_bound ha hs' (i := i) (mem_block.mpr ⟨hx.trans hj,hv.trans hi⟩)
    (t := t) ⟨ht.1,ht.2.trans hu⟩
  simpa only [trajectory,Real.dist_eq,Mild.freeX_add,add_neg_cancel,Mild.freeX_zero] using hb

/-- Convergence in the local mass norm uniformly on any bounded time
interval, after a single subsequence extraction. -/
theorem Budget.approximate (h : Budget ε F E) (ha : Approximation ε f a F)
    (hK : IsCompact K) (U : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 U, gap K (F i t) (candidate F t) ≤ η := by
  obtain ⟨C,hC,hc⟩ := transfer (entropy f) (half_pos hη)
  have he : Tendsto (fun i => C * geometric i) atTop (𝓝 0) := by
    simpa only [mul_zero] using geometric_zero.const_mul C
  filter_upwards [h.position_bound ha hK U,he.eventually (gt_mem_nhds (half_pos hη))]
    with i hi hj t ht
  let D (z : Phase) := remainder E i (freeX ε (-t) z.1 z.2,z.2)
  have hd : Integrable D (volume.prod volume) :=
    (measurePreserving_flight_shear ((-t)/ε)).integrable_comp_of_integrable
      (h.remainder_integral i).1
  have hm : (∫ z, D z ∂volume.prod volume) ≤ geometric i :=
    (integral_flight_shear ((-t)/ε) (remainder E i)).trans_le (h.remainder_integral i).2
  refine (hc (ha.slice i ht.1) (ha.limit_slice (h.limit ha) ht.1) hK hd
    (fun _ => h.remainder_nonneg _ _) (hi t ht)).trans ?_
  have hj' : C * geometric i < η/2 := hj
  exact (add_le_add ((mul_le_mul_of_nonneg_left hm hC.le).trans hj'.le) le_rfl).trans_eq
    (add_halves η)

/-- Local phase integrability and continuity hold on every closed
slab, including at the initial time. -/
theorem Budget.local_limit (h : Budget ε F E) (ha : Approximation ε f a F) (U : ℝ) :
    Renormalized.Local 0 U (candidate F) :=
  local_of_uniform (F := F)
    (fun i => joint_local ((ha.solution i).joint.mono Icc_subset_Ici_self))
    (fun _ ht _ hK => compact_mass (ha.limit_slice (h.limit ha) ht.1) hK)
    (fun _ hK _ hη => h.approximate ha hK U hη)

end LogLimit

/-- A compact family of comparison costs gives a measurable limiting
gas, with almost everywhere convergence on every time slice, the exact
initial value, and continuity in the local phase norm. -/
theorem Approximation.log_limit (h : Approximation ε f a F) (he : CompactCosts a F) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ G : Gas, Limit f (F ∘ σ) G ∧
      ∀ U ≥ 0, Renormalized.Local 0 U G := by
  obtain ⟨σ,hσ,E,hE⟩ := LogLimit.extraction h he
  exact ⟨σ,hσ,LogLimit.candidate (F ∘ σ),hE.limit (h.subseq hσ),
    fun U _ => hE.local_limit (h.subseq hσ) U⟩

end BoltzmannBlowup.Fluid.Global
