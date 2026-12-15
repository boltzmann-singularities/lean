module

public import BoltzmannBlowup.Fluid.LerayEntropy.Applications
public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds

/-!
# The unconditional example through all times

For the example of Remark 2 and its extensions in `sec:conclude`,
the zero fluid trajectory makes the initial scaled entropy tend to
zero. On every spatial ball the physical currents therefore vanish
in L¹ uniformly over the entire future half-line, along the original
sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open LerayEntropy

open Averaging LerayAveraging LerayMicro.Physical Energy

variable {T U t ε C : ℝ} {e : ℕ → ℝ} {F G : ℕ → Gas} {H : Gas}

private theorem velocity_cost (h : Renormalized ε 0 U H) (ht : t ∈ Icc 0 U) :
    Measurable (velocity (fluct ε H) t) ∧
    SquareBound volume (fun x => ‖velocity (fluct ε H) t x‖)
      (4 * ((ε^2)⁻¹ * Fluid.entropy (H 0))) := by
  have hh := fluct_slice h ht
  have hm : Measurable (velocity (fluct ε H) t) := by
    have hx : Measurable (field (fun _ => fluct ε H t)) :=
      hh.meas.comp (f := fun p : ST × Vel => (p.1.2,p.2)) (measurable_fst.snd.prodMk measurable_snd)
    exact (velocity_meas hx).comp (f := fun x => (t,x)) (measurable_const.prodMk measurable_id)
  obtain ⟨hi,hk⟩ := integrate_projection (K := 4) hh.memLp hh.meas (hm.norm.pow_const 2)
    (fun _ => sq_nonneg _) (fun _ hx => velocity_sq_le hx)
  refine ⟨hm,hm.norm,hi,hk.trans (mul_le_mul_of_nonneg_left (hh.le.trans ?_) (by norm_num))⟩
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h.entropy_le ht) (by positivity)

/-- Quantitative bound by the initial scaled entropy and the uniform
quadratic correction. No time factor occurs on the right. -/
theorem LerayEntropy.Family.current_bound (h : LerayEntropy.Family e F C) (n : ℕ)
    (ht : 0 ≤ t) (R : ℝ) :
    Integrable (current (e n) (F n) t) (BV R) ∧
    (∫ x, ‖current (e n) (F n) t x‖ ∂BV R) ≤ quadraticBound C R (e n) +
      Real.sqrt (((BV R).real univ + 1) * (4 * (((e n)^2)⁻¹ * Fluid.entropy (F n 0)))) := by
  obtain ⟨hm,hv⟩ := velocity_cost (h.solution n t ht) ⟨ht,le_rfl⟩
  have hk := reduce hv (show BV R ≤ volume from Measure.restrict_le_self)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hk.int
  have hl := hi.integrable (by norm_num)
  have hb := (one_bound (BV R)).widen (le_add_of_nonneg_right zero_le_one)
  have hw := cauchy (add_pos_of_nonneg_of_pos (measureReal_nonneg) zero_lt_one) hb hk
  simp only [one_mul] at hw
  have hx := (le_abs_self _).trans (Real.abs_le_sqrt hw)
  obtain ⟨hg,hd⟩ := gap_slice h n ht R
  have he : current (e n) (F n) t = gap (e n) (F n) t + velocity (fluct (e n) (F n)) t := by
    simp only [gap,Pi.sub_apply,sub_add_cancel]
  rw [he]
  refine ⟨hg.add hl,(integral_mono (hg.add hl).norm (hg.norm.add hl.norm)
    (fun _ => norm_add_le _ _)).trans ?_⟩
  rw [integral_add' hg.norm hl.norm]
  exact add_le_add hd hx

/-- In the zero-trajectory example the entire sequence of global currents
converges in spatial L¹ on each ball, uniformly over all nonnegative times.
This includes the terminal time T and the entire continuation. -/
theorem GlobalFamily.current_zero (h : GlobalFamily e T 0 F G) (hT : 0 < T)
    (R : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ≥ 0, Integrable (current (e n) (G n) t) (BV R) ∧
      (∫ x, ‖current (e n) (G n) t x‖ ∂BV R) ≤ δ := by
  obtain ⟨C,_,ha⟩ := h.family hT
  have ht : Tendsto (fun n => ((e n)^2)⁻¹ * Fluid.entropy (G n 0)) atTop (𝓝 0) := by
    simpa using h.entropy hT
  have hs := (ha.quadratic_limit R).add
    (((ht.const_mul 4).const_mul ((BV R).real univ + 1)).sqrt)
  simp only [mul_zero, Real.sqrt_zero,add_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn
  intro t hy
  exact ⟨(ha.current_bound n hy R).1,(ha.current_bound n hy R).2.trans hn.le⟩

end BoltzmannBlowup.Fluid
