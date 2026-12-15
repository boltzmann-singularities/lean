module

public import BoltzmannBlowup.Fluid.Spectral.FibreCost
public import BoltzmannBlowup.Fluid.LerayMicro.SourceBound

/-!
# Space-time estimates for the flux majorants

In Remark 4 after `sec:conclude`, `budget_box` bounds the
integrated cost on each compact box uniformly in the family.
By unweighted and weighted microscopic convergence,
`error_box` makes the remainder small without a subsequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging
open LerayAveraging (slab cylinder)
open LerayEntropy (fluct rate)
open LerayMicro (density density_nonneg density_bounds production micro_limit weighted_micro residual)
open LerayMicro.Source (Small production_box)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {U R C : ℝ} {W : Vel → ℝ}

private theorem density_box (h : LerayEntropy.Family e F C) (hU : 0 ≤ U) (R : ℝ) (n : ℕ) :
    Integrable (LerayMicro.density (fluct (e n) (F n))) (box U R) ∧
      (∫ z, LerayMicro.density (fluct (e n) (F n)) z ∂box U R) ≤ U*C := by
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hd := density_bounds h n hU
  exact ⟨hd.1.mono_measure hl,
    (integral_mono_measure hl (ae_of_all _ (density_nonneg _)) hd.1).trans hd.2⟩

/-- Finite and uniformly bounded mass of the local budget. -/
theorem budget_box (h : LerayEntropy.Family e F C) (hU : 0 ≤ U) (R : ℝ) (n : ℕ) :
    Integrable (localBudget (e n) (F n)) (box U R) ∧
      (∫ z, localBudget (e n) (F n) z ∂box U R) ≤ (box U R).real univ + U*C + C := by
  have hd := density_box h hU R n
  have hp := production_box h hU R n
  have he (z) : localBudget (e n) (F n) z =
      1 + LerayMicro.density (fluct (e n) (F n)) z + production (e n) (F n) z := by
    rw [localBudget,size_sq,size_sq]
    rfl
  have hi : Integrable (fun z => 1 + LerayMicro.density (fluct (e n) (F n)) z) (box U R) :=
    (integrable_const _).add hd.1
  rw [funext he]
  refine ⟨hi.add hp.1,?_⟩
  rw [integral_add hi hp.1, integral_add (integrable_const _) hd.1,
    integral_const,smul_eq_mul,mul_one]
  exact add_le_add (add_le_add le_rfl hd.2) hp.2

private theorem sqrt_mem {f : ST → ℝ} (hi : Integrable f (box U R)) (hn : ∀ z, 0 ≤ f z) :
    MemLp (fun z => Real.sqrt (f z)) 2 (box U R) := by
  refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
    hi.aestronglyMeasurable)).mpr ?_
  simpa only [Function.comp_apply,Real.sq_sqrt (hn _)] using hi

private theorem paired_small (h : LerayEntropy.Family e F C) (hU : 0 ≤ U)
    {f : ℕ → ST → ℝ} (hf : Small U R f) (hn : ∀ n z, 0 ≤ f n z) :
    Small U R (fun n z => Real.sqrt (LerayMicro.density (fluct (e n) (F n)) z) * Real.sqrt (f n z)) := by
  have hi (n) := density_box h hU R n
  have ha (n) := sqrt_mem (hi n).1 (density_nonneg _)
  have hb (n) := sqrt_mem (hf.int n) (hn n)
  refine ⟨fun n => (ha n).integrable_mul (hb n),?_⟩
  have ht := hf.zero.sqrt.const_mul (Real.sqrt (U*C))
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [Real.norm_eq_abs]
  refine (pair_le (ha n) (hb n)).trans ?_
  simp only [size, Real.sq_sqrt (hn n _), Real.sq_sqrt (density_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hi n).2) (Real.sqrt_nonneg _)

/-- The full error cost tends to zero in integral on every bounded box. -/
theorem error_box (h : LerayEntropy.Family e F C) (hU : 0 < U) (hR : 0 < R)
    (hw : Function.HasTemperateGrowth W) :
    Small U R (fun n => localError W (e n) (F n)) := by
  have ht : Tendsto (fun n => e n + e n ^ 2) atTop (𝓝 0) := by
    simpa using h.small.add (h.small.pow 2)
  have he : Small U R (fun n z => (e n + e n ^ 2) *
      (1 + size volume (fluct (e n) (F n) z.1 z.2) ^ 2)) := by
    simp only [size_sq,mul_add,mul_one]
    exact (Small.constant ht U R).add (Small.energy h hU.le R ht)
  have hm := micro_limit h hU hR
  have hd := weighted_micro h hU hR ratio_linearised hw
  have hm' := paired_small h hU.le (Small.average hm.1 hm.2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hd' := paired_small h hU.le (Small.average hd.1 hd.2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  exact (he.add hm').add hd'

end BoltzmannBlowup.Fluid.Spectral
