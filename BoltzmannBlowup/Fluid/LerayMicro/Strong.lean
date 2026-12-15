module

public import BoltzmannBlowup.Fluid.LerayMicro.Observable
public import BoltzmannBlowup.Fluid.LerayAveraging.Main
public import BoltzmannBlowup.Fluid.LerayFlight.Main

/-!
# Strong approximation by the hydrodynamic projection

For Remark 4 (`sec:conclude`), a bounded renormalisation with the right
linearisation converges to its projected part even in the presence of
polynomial velocity weights. We combine the microscopic limit with the
short-flight estimate directly for families of renormalised solutions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {C U R a : ℝ} {q : ℝ → ℝ} {W : Vel → ℝ} {G : ℕ → Gas} {e : ℕ → ℝ}

/-- Microscopic convergence as a real limit of integrals, including
square integrability for every member. -/
theorem micro_limit (h : LerayEntropy.Family e G C) (hU : 0 < U) (hR : 0 < R) :
    (∀ n, MemLp (field (residual (fluct (e n) (G n)))) 2 (cylinder U R)) ∧
    Tendsto (fun n => ∫ p, field (residual (fluct (e n) (G n))) p ^ 2 ∂cylinder U R)
      atTop (𝓝 0) := by
  constructor
  · intro n
    have hc := control_extend h n hU.le
    have hm : AEStronglyMeasurable (field (residual (fluct (e n) (G n)))) (cylinder U R) := by
      refine hc.residual_meas.aestronglyMeasurable.congr ?_
      filter_upwards [original_profiles (e n) U R (G n)] with p hp
      simp only [field,residual,hp]
    exact (memLp_two_iff_integrable_sq hm).mpr (original_micro h n hU.le R)
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [h.micro h.short U R _ hU hR (half_pos hδ)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hn.trans_lt (half_lt_self hδ)

/-- Local decay of the unweighted squared difference. -/
theorem difference_zero (h : LerayEntropy.Family e G C) (hU : 0 < U) (hR : 0 < R)
    (hq : Linearised q a) :
    Tendsto (fun n => ∫ p, field (difference q a (e n) (G n)) p ^ 2 ∂cylinder U R)
      atTop (𝓝 0) := by
  obtain ⟨D,_,hd⟩ := hq.estimates
  have hl := ((deviation_zero h h.short hU hR).const_mul (2*D)).add
    ((micro_limit h hU hR).2.const_mul (2*a^2))
  rw [mul_zero,mul_zero,zero_add] at hl
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hl
  have hi := (deviation_int h n hU.le R).const_mul (2*D)
  have hj := (original_micro h n hU.le R).const_mul (2*a^2)
  let H := fluct (e n) (G n)
  let f := field (difference q a (e n) (G n))
  have hb : ∀ᵐ p ∂cylinder U R, f p ^ 2 ≤
      2*D * deviationCost (e n) H p + 2*a^2 * field (residual H) p ^ 2 := by
    filter_upwards [field_nonnegative (h.solution n U hU.le) R] with p hp
    have he := linear_error (h.positive n) hp (q := q) (a := a) (D := D)
      (fun z hz => (hd z hz).2)
    let b := sqrtM p.2 * q (field (G n) p / M p.2) / e n
    let c := Spectral.P (H p.1.1 p.1.2) p.2
    change (b - a*c)^2 ≤ 2*D * deviationCost (e n) H p + 2*a^2 * (field H p - c)^2
    change (b - a * field H p)^2 ≤ D * deviationCost (e n) H p at he
    linarith only [he,sq_nonneg (b - 2*a * field H p + a*c)]
  have hf : Integrable (fun p => f p ^ 2) (cylinder U R) := by
    refine (hi.add hj).mono' ((difference_meas h n hU.le R hq.meas a).pow 2) ?_
    filter_upwards [hb] with p hp
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (integral_mono_ae hf (hi.add hj) hb).trans_eq ?_
  rw [integral_add' hi hj,integral_const_mul,integral_const_mul]

/-- Weighted strong approximation of a renormalised density ratio by the
linearisation applied to the macroscopic projection. -/
theorem weighted_micro (h : LerayEntropy.Family e G C) (hU : 0 < U) (hR : 0 < R)
    (hq : Linearised q a) (hw : Function.HasTemperateGrowth W) :
    (∀ n, MemLp (fun p => W p.2 * field (difference q a (e n) (G n)) p)
      2 (cylinder U R)) ∧
    Tendsto (fun n => ∫ p, (W p.2 * field (difference q a (e n) (G n)) p)^2
      ∂cylinder U R) atTop (𝓝 0) := by
  obtain ⟨_,hi⟩ := cost_uniform h hU.le R hq (hw.pow 2) (fun _ => sq_nonneg _)
  obtain ⟨B,hb⟩ := cost_uniform h hU.le R hq (hw.pow 4)
    (fun v => by change 0 ≤ W v ^ 4; positivity)
  let f := fun n => field (difference q a (e n) (G n))
  have hf (n) : Integrable (fun p => (W p.2 * f n p)^2) (cylinder U R) := by
    simp only [mul_pow]
    exact (hi n).1
  constructor
  · intro n
    have hm := ((hw.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
      (difference_meas h n hU.le R hq.meas a))
    exact (memLp_two_iff_integrable_sq hm).mpr (hf n)
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨b,hb',hd⟩ := small_multiple B (half_pos hδ)
    have he := (difference_zero h hU hR hq).const_mul b⁻¹
    rw [mul_zero] at he
    filter_upwards [he.eventually (gt_mem_nhds (half_pos hδ))] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hj := (hb n).1.const_mul b
    obtain ⟨_,hk⟩ := cost_uniform h hU.le R hq
      (Function.HasTemperateGrowth.const (1:ℝ)) (fun _ => zero_le_one)
    have hl : Integrable (fun p => f n p ^ 2) (cylinder U R) := by
      refine (hk n).1.congr (ae_of_all _ fun p => ?_)
      simp only [cost,f,one_mul]
    have ht := hl.const_mul b⁻¹
    refine (integral_mono (hf n) (hj.add ht) ?_).trans_lt ?_
    · intro p
      change (W p.2 * f n p)^2 ≤
        b * (W p.2 ^ 4 * f n p ^ 2) + b⁻¹ * f n p ^ 2
      have hy : W p.2 ^ 2 ≤ b * W p.2 ^ 4 + b⁻¹ := by
        field_simp
        nlinarith only [sq_nonneg (b*W p.2^2 - 1),mul_nonneg hb'.le (sq_nonneg (W p.2))]
      linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg (f n p))]
    · rw [integral_add' hj ht,integral_const_mul,integral_const_mul]
      exact lt_of_lt_of_eq (add_lt_add
        ((mul_le_mul_of_nonneg_left (hb n).2 hb'.le).trans_lt hd) hn) (add_halves δ)

/-- Uniform spatial translation continuity on bounded cylinders with
the entire velocity space. -/
theorem spatial_fluct (h : LerayEntropy.Family e G C) :
    SpatialV (fun n => fluct (e n) (G n)) :=
  (LerayAveraging.of_fluct h h.short).spatialV (h.micro h.short)

end BoltzmannBlowup.Fluid.LerayMicro
