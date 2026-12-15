module

public import BoltzmannBlowup.Fluid.LerayAveraging.Strong
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Spatial testing at almost every time

For the endpoint term of the momentum equation in Remark 4
(`sec:conclude`), test the velocity with a smooth compactly
supported vector field. Local L² convergence gives convergence
in measure in time, so one subsequence works almost everywhere
for all three components of this fixed test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid

open Averaging LerayEntropy LerayFlight

variable {U : ℝ} {e : ℕ → ℝ} {p : ℕ → Scalar} {W : Probe}

namespace LerayAveraging

open Energy

variable {u : ℕ → Field} {v : Field} {φ : Potential}

private theorem in_measure {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ n, SquareBound (times U) (f n) (a n))
    (ha : Tendsto a atTop (𝓝 0)) :
    TendstoInMeasure (times U) f atTop 0 := by
  let F (n) := (hf n).memLp.toLp (f n)
  have ht : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun n => Real.sqrt (a n))
      (fun _ => norm_nonneg _)
      (fun n => Real.le_sqrt_of_sq_le ?_) ?_)
    · rw [show F n = (hf n).memLp.toLp (f n) from rfl, square_norm]
      exact (hf n).le
    · simpa using ha.sqrt
  exact ((tendstoInMeasure_of_tendsto_Lp ht).congr_left
    (fun n => (hf n).memLp.coeFn_toLp)).congr_right (Lp.coeFn_zero _ _ _)

/-- Against any fixed smooth compact scalar test, the velocity discrepancy
vanishes in measure in time. -/
theorem VelocityData.test_measure (h : VelocityData U u v)
    (ha : Acoustic e p u) (hφ : Good φ) (i : Fin 3) :
    TendstoInMeasure (times U)
      (fun n t => (∫ x, u n t x i * φ x) - ∫ x, v t x i * φ x) atTop 0 := by
  obtain ⟨r,hr⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0:Vel)
  let R := max r 1
  have hR : 0 < R := lt_max_of_lt_right zero_lt_one
  have hs : tsupport φ ⊆ Metric.closedBall (0:Vel) R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let A := (∫ x, φ x ^ 2) + 1
  have hA : 0 < A := by unfold A; positivity
  have hw : SquareBound (BV R) φ A :=
    reduce (hφ.sq.widen (le_add_of_nonneg_right zero_le_one)) Measure.restrict_le_self
  obtain ⟨_,_,hb⟩ := h.difference i
  let d (n) := discrepancy U (u n) v i
  have hμ : box U R ≤ volume := by rw [box_eq]; exact Measure.restrict_le_self
  have hi (n) : SquareBound (times U) (observation φ (d n))
      (A * ∫ z, d n z ^ 2 ∂box U R) := by
    have he : observation φ (d n) = fun t => ∫ x, φ x * d n (t,x) ∂BV R := by
      funext t
      unfold observation
      simp_rw [mul_comm _ (φ _)]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        by rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hz => hx (hs hz)), zero_mul]
    rw [he]
    exact project_bound hA hw (.of_int (hb n).meas (reduce (hb n) hμ).int)
  refine (in_measure hi (by simpa using
    (h.compact ha (ha.gradientControl h.positive) hR i).const_mul A)).congr_left fun n => ?_
  have hv := h.weak i
  filter_upwards [phase_slice (hv.seq n), phase_slice hv.limit,
      ae_restrict_mem measurableSet_Icc] with t ht ht' ht''
  change (∫ x, (trim U (u n) i (t,x) - trim U v i (t,x)) * φ x) = _
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x => trim U (u n) i (t,x) * φ x)
    (g := fun x => trim U v i (t,x) * φ x)
    (ht.integrable_mul hφ.sq.memLp) (ht'.integrable_mul hφ.sq.memLp)]
  simp only [trim_eq (z := (t,_)) _ _ ht'']
private theorem common_subseq {g : Fin 3 → ℕ → ℝ → ℝ}
    (hg : ∀ i, TendstoInMeasure (times U) (g i) atTop 0) (s : Finset (Fin 3)) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ᵐ t ∂times U, ∀ i ∈ s,
      Tendsto (fun n => g i (σ n) t) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, tendsto_id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hσ,hs⟩ := ih
    obtain ⟨τ,hτ,ht⟩ := ((hg i).comp hσ).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ,hσ.comp hτ.tendsto_atTop,?_⟩
    filter_upwards [hs,ht] with t hs' ht' j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact ht'
    exact (hs' j hj').comp hτ.tendsto_atTop

/-- For a fixed field of tests all three limiting pairings agree almost everywhere
in time along one subsequence. -/
theorem VelocityData.testing (h : VelocityData U u v)
    (ha : Acoustic e p u) (hW : ∀ i, Korn.Kernel (W i)) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ᵐ t ∂times U,
      Tendsto (fun n => ∑ j, ∫ x, u (σ n) t x j * W j x)
        atTop (𝓝 (∑ j, ∫ x, v t x j * W j x)) := by
  have hw (i) : Good (W i) := ⟨(hW i).smooth,(hW i).compact⟩
  obtain ⟨σ,hσ,hh⟩ := common_subseq (fun i => h.test_measure ha (hw i) i) Finset.univ
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hh] with t ht
  refine tendsto_finsetSum _ fun i hi => ?_
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_zero] using (ht i hi).norm)

end LerayAveraging

namespace LerayEntropy

variable {F : ℕ → Gas} {h : Gas} {q : Rate} {C : ℝ}

/-- Along a subsequence, the tested macroscopic velocity converges at
almost every endpoint of the time interval. -/
theorem Convergence.velocity_testing (hc : Convergence e F h q) (hF : Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 ≤ U) (hW : ∀ i, Korn.Kernel (W i)) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ᵐ t ∂volume.restrict (Icc 0 U),
      Tendsto (fun n => ∑ j, ∫ x, velocity (fluct (e (σ n)) (F (σ n))) t x j * W j x)
        atTop (𝓝 (∑ j, ∫ x, velocity h t x j * W j x)) := by
  have hV : 0 < U+1 := by positivity
  obtain ⟨σ,hσ,ht⟩ := (LerayAveraging.velocity_data hc hF hV).testing ha hW
  exact ⟨σ,hσ,ht.filter_mono (ae_mono (Measure.restrict_mono_set _ (Icc_subset_Icc_right
    (le_add_of_nonneg_right zero_le_one))))⟩

end LerayEntropy

end BoltzmannBlowup.Fluid
