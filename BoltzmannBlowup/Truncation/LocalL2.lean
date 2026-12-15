module

public import BoltzmannBlowup.Conservation.Transport
public import BoltzmannBlowup.Truncation.Limit
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Strong convergence of the truncated solutions on time slices

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`), uses local L²
convergence at fixed time. The envelope itself is square integrable
after a free shear, giving the global estimate
`tendsto_truncated_solution_L2` as well as the stated local conclusion
`tendsto_truncated_solution_local_L2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d R : ℝ} {f : Gas}

/-- Measurability of a phase slice at each fixed time. -/
theorem GasBall.phase_measurable (hf : GasBall k R f) (t : ℝ) :
    Measurable (fun z : Vel × Vel => f t z.1 z.2) :=
  hf.1.comp (show Measurable (fun z : Vel × Vel => (t,z)) by fun_prop)

/-- A translation in position leaves an integrable Gaussian and a
squared velocity tail bounded by the fourth-order tail. -/
theorem envelope_sq_integrable (k : Kernel) (t : ℝ) :
    Integrable (fun z : Vel × Vel => envelope k t z.1 z.2 ^ 2) (volume.prod volume) := by
  have hg : Integrable (fun w : Vel => Real.exp (-‖w‖ ^ 2)) := by
    simpa only [sub_zero, one_smul] using integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have h := (measurePreserving_flight_shear (1-t)).integrable_comp_of_integrable
    (hg.mul_prod fourth_tail_integrable)
  have hm : Measurable (fun z : Vel × Vel => envelope k t z.1 z.2 ^ 2) := by
    unfold envelope profile bracket focusY
    fun_prop
  refine h.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖envelope k t z.1 z.2 ^ 2‖ ≤
    Real.exp (-‖focusY t z.1 z.2‖ ^ 2) * (1 / bracket z.2 ^ 4)
  have hv : 1 ≤ bracket z.2 := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hp : profile k z.2 ^ 2 ≤ 1 / bracket z.2 ^ 4 := by
    refine (pow_le_pow_left₀ (profile_pos k z.2).le (profile_le_cubic k z.2) 2).trans ?_
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (pow_pos (bracket_pos z.2) _) (pow_le_pow_right₀ hv (by decide))
  rw [Real.norm_of_nonneg (sq_nonneg _), envelope, mul_pow, mul_comm]
  refine mul_le_mul ?_ hp (sq_nonneg _) (Real.exp_pos _).le
  rw [sq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- For densities in a common positive ball, pointwise convergence
implies L² convergence with respect to any restriction of phase volume. -/
theorem tendsto_phase_L2_of_pointwise {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Gas} (hF : ∀ i, GasBall k R (F i)) (hf : GasBall k R f)
    (t : ℝ) (h : ∀ x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    {μ : Measure (Vel × Vel)} (hμ : μ ≤ volume.prod volume) :
    Tendsto (fun i => eLpNorm (fun z : Vel × Vel => F i t z.1 z.2 - f t z.1 z.2) 2 μ)
      l (𝓝 0) := by
  let g := fun (i : ι) (z : Vel × Vel) => F i t z.1 z.2 - f t z.1 z.2
  have hm (i : ι) : Measurable (g i) :=
    ((hF i).phase_measurable t).sub (hf.phase_measurable t)
  have hsq (i : ι) : Measurable (fun z => ‖g i z‖ ^ 2) := (hm i).norm.pow_const _
  have hi := ((envelope_sq_integrable k t).mono_measure hμ).const_mul (R ^ 2)
  have hb (i : ι) (z : Vel × Vel) : ‖‖g i z‖ ^ 2‖ ≤ R ^ 2 * envelope k t z.1 z.2 ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (hf.nonneg ..)).trans ((hF i).le ..),
      (sub_le_self _ ((hF i).nonneg ..)).trans (hf.le ..)⟩
  have hs : Tendsto (fun i => ∫ z, ‖g i z‖ ^ 2 ∂μ) l (𝓝 0) := by
    rw [← integral_zero (μ := μ) (Vel × Vel) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (hsq i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall (hb i)) hi
      (Eventually.of_forall fun z => ?_)
    simpa only [g, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((h z.1 z.2).sub_const (f t z.1 z.2)).norm.pow 2
  have he (i : ι) : eLpNorm (g i) 2 μ = ENNReal.ofReal (Real.sqrt (∫ z, ‖g i z‖ ^ 2 ∂μ)) := by
    have hg : MemLp (g i) 2 μ := (memLp_two_iff_integrable_sq_norm
      (hm i).aestronglyMeasurable).mpr
      (hi.mono' (hsq i).aestronglyMeasurable (Eventually.of_forall (hb i)))
    rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  change Tendsto (fun i => eLpNorm (g i) 2 μ) l (𝓝 0)
  simpa only [he, Real.sqrt_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hs.sqrt

/-- Strong L² convergence on the whole phase space at every fixed time. -/
theorem tendsto_truncated_solution_L2 (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (t : ℝ) :
    Tendsto (fun R => eLpNorm (fun z : Vel × Vel =>
      solutionFor k (truncatedDatum k d R) t z.1 z.2 - solutionFor k (datum k d) t z.1 z.2)
      2 (volume.prod volume)) atTop (𝓝 0) :=
  tendsto_phase_L2_of_pointwise
    (fun R => ((admissible_truncatedDatum k hd R).solution hd hs).1)
    ((admissible_datum k hd).solution hd hs).1 t (tendsto_truncated_solution k hd hs t) le_rfl

/-- In particular the L² convergence of §2.9 holds on every compact
set, and more generally on every restriction of phase volume. -/
theorem tendsto_truncated_solution_local_L2 (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (t : ℝ) (S : Set (Vel × Vel)) :
    Tendsto (fun R => eLpNorm (fun z : Vel × Vel =>
      solutionFor k (truncatedDatum k d R) t z.1 z.2 - solutionFor k (datum k d) t z.1 z.2)
      2 ((volume.prod volume).restrict S)) atTop (𝓝 0) :=
  tendsto_phase_L2_of_pointwise
    (fun R => ((admissible_truncatedDatum k hd R).solution hd hs).1)
    ((admissible_datum k hd).solution hd hs).1 t (tendsto_truncated_solution k hd hs t)
    Measure.restrict_le_self

end BoltzmannBlowup
