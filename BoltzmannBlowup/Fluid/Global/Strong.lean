module

public import BoltzmannBlowup.Fluid.BalanceLimit.Entropy

/-!
# Strong convergence with no velocity cutoff

Remark 4 (`sec:conclude`). Young’s inequality controls the whole velocity
space by the entropy budget and an integrable multiple of the
Maxwellian. We extract a sequence whose local velocity errors are
summable for almost every space-time point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Passage
open Renormalized (localVolume)

variable {ε U R : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- Keeping all velocities in a bounded cylinder. -/
abbrev cylinder (U R : ℝ) := (volume.restrict (Icc 0 U)).prod (localVolume R)

/-- Restriction to the cylinder only decreases the measure. -/
theorem cylinder_le (U R : ℝ) : cylinder U R ≤ Renormalized.slab 0 U :=
  Measure.prod_mono le_rfl (Renormalized.localVolume_le R)

/-- Restricting to a further subsequence preserves the limit. -/
theorem Limit.subseq (hl : Limit f F G) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Limit f (F ∘ σ) G :=
  ⟨hl.measurable,hl.nonnegative,hl.initial,fun t ht =>
    (hl.slice t ht).mono fun _ h => h.comp hσ.tendsto_atTop⟩

/-- Capped solutions converge strongly in bounded time and position,
including their velocity tails. -/
theorem Approximation.strong (h : Approximation ε f a F) (hl : Limit f F G)
    (hU : 0 ≤ U) (R : ℝ) :
    Strong (cylinder U R) (fun i p => F i p.1 p.2.1 p.2.2) (fun p => G p.1 p.2.1 p.2.2) := by
  have hs := (slab_budget h hU).mono (cylinder_le U R)
  have ht := ae_mono (cylinder_le U R) (slab_time U)
  refine hs.strong ?_ (ae_mono (cylinder_le U R) (gas_ae h hl hU)) ?_
  · intro i
    have hm : Measurable (fun p : ℝ × Phase => Moments.extend U (F i) p.1 p.2.1 p.2.2) :=
      extended h hU i
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ht] with p hp
    exact congrFun (congrFun (Moments.extend_eq (F i) hp) _) _

  intro δ hδ
  let W := volume.restrict (Metric.closedBall (0:Vel) R)
  let : IsFiniteMeasure W := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  refine ⟨fun p => δ * Real.exp δ⁻¹ * M p.2.2,
    ((integrable_M.const_mul _).comp_snd W).comp_snd _,fun i => ?_⟩
  filter_upwards [ht] with p hp
  have hn := ((h.solution i).positive _ hp.1 p.2.1 p.2.2).le
  rw [abs_of_nonneg hn,add_comm]
  exact Renormalized.density_dom _ hn hδ

/-- Absolute velocity error before integration in space and time. -/
def diff (F G : Gas) (p : ℝ × Phase) := |F p.1 p.2.1 p.2.2 - G p.1 p.2.1 p.2.2|

/-- A subsequence with summable errors on all bounded cylinders. -/
theorem Approximation.summable_subseq (h : Approximation ε f a F) (hl : Limit f F G) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ U ≥ (0:ℝ), ∀ R : ℝ,
      Summable (fun n => ∫ p, diff (F (σ n)) G p ∂cylinder U R) := by
  have he (n : ℕ) : ∀ᶠ k in atTop,
      (∫ p, diff (F k) G p ∂cylinder n n) ≤ (1/2:ℝ)^n :=
    (h.strong hl (Nat.cast_nonneg n) n).convergence.eventually
      (ge_mem_nhds (by positivity))
  obtain ⟨σ,hσ,hs⟩ := extraction_forall_of_eventually he
  refine ⟨σ,hσ,fun U _ R => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge (max U R)
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => ?_) ((summable_nat_add_iff N).mpr summable_geometric_two)
  have hb := hN.trans (Nat.cast_le.mpr (Nat.le_add_left N n))
  have hm : cylinder U R ≤ cylinder (n+N : ℕ) (n+N : ℕ) :=
    Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc_right (le_max_left U R |>.trans hb)) le_rfl)
      (Measure.prod_mono (Measure.restrict_mono
        (Metric.closedBall_subset_closedBall (le_max_right U R |>.trans hb)) le_rfl) le_rfl)
  have hx := h.strong hl (Nat.cast_nonneg (n+N)) (n+N:ℕ)
  exact (integral_mono_measure hm (.of_forall fun _ => abs_nonneg _)
    ((hx.terms (σ (n+N))).sub hx.limit).abs).trans (hs _)

end Global

end BoltzmannBlowup.Fluid
