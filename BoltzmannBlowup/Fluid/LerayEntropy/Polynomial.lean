module

public import BoltzmannBlowup.Fluid.LerayEntropy.Boundary

/-!
# Testing the leading equation without a velocity cutoff

For the Leray limit in Remark 4 of `sec:conclude`, both sides of the
leading equation pass to the weak L² limit. An expanding velocity
cutoff then allows the constant and stress tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open LerayAveraging
open Pressure (D)

variable {U C : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {ψ W : Vel → ℝ}
    {h : Gas} {q : Rate}

/-- The leading equation on every finite slab for a compact velocity test. -/
theorem compact_identity (hc : Convergence e F h q) (hf : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (hw : Korn.Kernel W) :
    4 * (∑ i, ∫ z, probe volume h (D i ψ) (transportTest W i) z ∂slab U) =
      ∫ z, probe collisionVolume q ψ (jumpTest W) z ∂slab U := by
  have ht := target_zero hf hU hs hw
  have he (n : ℕ) := (target_integral (hf.fluct_window n hU).1 (hf.rate_window n hU).1
    hs hw).2
  simp_rw [he,← Finset.mul_sum] at ht
  have ha (i : Fin 3) := weak_probe (s := fun n => fluct (e n) (F n))
    (hc.phase U hU) (hs.derivative i).memLp (weighted_mem (hw.coord i))
  have hb := weak_probe (s := fun n => rate (e n) (F n)) (hc.pair U hU) hs.memLp
    (Spectral.jump_memLp (weighted_mem hw))
  have hd := ((tendsto_finsetSum Finset.univ (fun i _ => ha i)).const_mul 2).add
    (hb.const_mul (-(1/2:ℝ)))
  have hi := tendsto_nhds_unique ht hd
  unfold transportTest jumpTest
  linarith only [hi]

private theorem probe_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : ℝ → Vel → X → ℝ} {v b : X → ℝ} {w : ℕ → X → ℝ}
    (hf : MemLp (flatten f) 2 (window μ U)) (hs : Korn.Kernel ψ)
    (hv : MemLp v 2 μ) (hw : ∀ n, MemLp (w n) 2 μ) (hb : MemLp b 2 μ)
    (he : ∀ n x, |w n x| ≤ b x)
    (ht : ∀ x, ∀ᶠ n in atTop, w n x = v x) :
    Tendsto (fun n => ∫ z, probe μ f ψ (w n) z ∂slab U) atTop
      (𝓝 (∫ z, probe μ f ψ v z ∂slab U)) := by
  simp_rw [(fun n => (probe_integral hf hs.memLp (hw n)).2), (probe_integral hf hs.memLp hv).2]
  have hi := hf.abs.integrable_mul (test_mem hs.memLp.abs hb U)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (hf.integrable_mul (test_mem hs.memLp (hw n) U)).aestronglyMeasurable) hi ?_ ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    simp only [tensorTest,Pi.mul_apply,Pi.abs_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he n _) (abs_nonneg _))
      (abs_nonneg _)
  · refine ae_of_all _ fun z => Filter.EventuallyEq.tendsto ?_
    filter_upwards [ht z.2.2] with n hn
    simp only [tensorTest,hn]

private def bump (n : ℕ) : ContDiffBump (0:Vel) := ⟨n+1,n+2,by positivity,by linarith⟩

private def truncate (W : Vel → ℝ) (n : ℕ) (v : Vel) := W v * bump n v

private theorem compact (hw : ContDiff ℝ ∞ W) (n : ℕ) : Korn.Kernel (truncate W n) :=
  ⟨hw.mul (bump n).contDiff,(bump n).hasCompactSupport.mul_left (f := W)⟩

private theorem eventual (W : Vel → ℝ) (v : Vel) :
    ∀ᶠ n in atTop, truncate W n v = W v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v‖)] with n hn
  have hv : v ∈ Metric.closedBall (0:Vel) (bump n).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  rw [truncate,(bump n).one_of_mem_closedBall hv,mul_one]

private theorem truncated_abs (W : Vel → ℝ) (n : ℕ) (v : Vel) :
    |truncate W n v| ≤ |W v| := by
  rw [truncate,abs_mul,abs_of_nonneg (bump n).nonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) (bump n).le_one

private theorem abs_sum (W : Vel → ℝ) (n : ℕ) (z : Vel × Vel) :
    |Spectral.sum (weighted (truncate W n)) z| ≤ Spectral.sum |weighted W| z := by
  refine (abs_add_le ..).trans ?_
  simp only [Spectral.sum,weighted,Pi.abs_apply,abs_mul,abs_of_pos (sqrtM_pos _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (truncated_abs W n _) (sqrtM_pos _).le)
      (sqrtM_pos _).le)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (truncated_abs W n _) (sqrtM_pos _).le)
      (sqrtM_pos _).le)

private theorem jump_limit (hc : Convergence e F h q) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (hw : Function.HasTemperateGrowth W) :
    Tendsto (fun n => ∫ z, probe collisionVolume q ψ (jumpTest (truncate W n)) z ∂slab U)
      atTop (𝓝 (∫ z, probe collisionVolume q ψ (jumpTest W) z ∂slab U)) := by
  have hi : MemLp (weighted W) 2 volume := memLp_sqrtM_mul hw
  have hb := Spectral.sum_memLp hi.abs
  refine probe_limit (hc.pair U hU).limit hs (Spectral.jump_memLp hi)
    (fun n => Spectral.jump_memLp (weighted_mem (compact hw.1 n)))
    ((hb.comp_measurePreserving after_preserving).add
      (hb.comp_measurePreserving before_preserving)) ?_ ?_
  · intro n p
    exact (abs_sub ..).trans (add_le_add (abs_sum W n _) (abs_sum W n _))
  intro p
  filter_upwards [eventual W (afterPair p).1,eventual W (afterPair p).2,
    eventual W (beforePair p).1,eventual W (beforePair p).2] with n h₁ h₂ h₃ h₄
  simp only [jumpTest,Spectral.jump,Spectral.sum,weighted,h₁,h₂,h₃,h₄]

private theorem streaming_limit (hc : Convergence e F h q) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (hw : Function.HasTemperateGrowth W) (i : Fin 3) :
    Tendsto (fun n => ∫ z,
      probe volume h (D i ψ) (transportTest (truncate W n) i) z ∂slab U) atTop
      (𝓝 (∫ z, probe volume h (D i ψ) (transportTest W i) z ∂slab U)) := by
  have hi : MemLp (transportTest W i) 2 volume :=
    memLp_sqrtM_mul ((temperate_coord i).mul hw)
  refine probe_limit (hc.phase U hU).limit (hs.derivative i) hi
    (fun n => weighted_mem ((compact hw.1 n).coord i)) hi.abs ?_ ?_
  · intro n v
    simp only [transportTest,weighted,Pi.abs_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (truncated_abs W n _) (abs_nonneg _)) (abs_nonneg _)
  intro v
  filter_upwards [eventual W v] with n hn
  simp only [transportTest,weighted,hn]

/-- The distributional leading equation for every temperate velocity test. -/
theorem polynomial_identity (hc : Convergence e F h q) (hf : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (hw : Function.HasTemperateGrowth W) :
    4 * (∑ i, ∫ z, probe volume h (D i ψ) (transportTest W i) z ∂slab U) =
      ∫ z, probe collisionVolume q ψ (jumpTest W) z ∂slab U := by
  have ht := (tendsto_finsetSum Finset.univ
    (fun i _ => streaming_limit hc hU hs hw i)).const_mul 4
  refine tendsto_nhds_unique (ht.congr ?_) (jump_limit hc hU hs hw)
  exact fun n => compact_identity hc hf hU hs (compact hw.1 n)

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
