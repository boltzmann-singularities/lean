module

public import BoltzmannBlowup.Fluid.LerayMicro.CurrentGap

/-!
# The actual and linearised currents on global solutions

For Remark 4 (`sec:conclude`), the quadratic current error on a spatial
ball has a time-uniform bound coming from entropy. We integrate the
bound over a slab without requiring joint measurability outside it.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Physical

open Averaging LerayAveraging LerayEntropy Energy

variable {ε t U R C : ℝ} {G : Gas} {e : ℕ → ℝ} {F : ℕ → Gas}

/-- Agreement of the time extensions of the velocity correction. -/
theorem gap_extend (ε : ℝ) (G : Gas) (ht : t ∈ Icc 0 U) :
    gap ε (extend U G) t = gap ε G t := by
  have he : fluct ε (extend U G) t = fluct ε G t := by
    funext x v
    rw [fluct,fluct,extend_eq _ ht]
  have hc : current ε (extend U G) t = current ε G t := by
    funext x
    simp only [current,extend_eq _ ht]
  funext x
  simp only [gap,Pi.sub_apply,hc,velocity,he]

/-- Measurability of the unextended vector gap on the box. -/
theorem gap_local_meas (h : Renormalized ε 0 U G) (R : ℝ) :
    AEStronglyMeasurable (Function.uncurry (gap ε G)) (box U R) := by
  refine (gap_meas (extend_meas h) ε).aestronglyMeasurable.congr ?_
  have ht : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  exact congrFun (gap_extend ε G hz) z.2

/-- The unprojected vector difference satisfies the same entropy
estimate as the first moment of the quadratic correction. -/
theorem gap_slice (h : LerayEntropy.Family e F C) (n : ℕ) (ht : 0 ≤ t) (R : ℝ) :
    Integrable (gap (e n) (F n) t) (BV R) ∧
    (∫ x, ‖gap (e n) (F n) t x‖ ∂BV R) ≤ quadraticBound C R (e n) := by
  obtain ⟨hi,he⟩ := h.quadratic_moment n ht R
  have hf := h.solution n t ht
  have hm : Measurable (gap (e n) (F n) t) := by
    rw [← gap_extend (e n) (F n) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)]
    exact (gap_meas (extend_meas hf) _).comp (f := fun x => (t,x))
      (measurable_const.prodMk measurable_id)
  have hn := (hf.finiteEntropy (t := t) ⟨ht,le_rfl⟩).local_nonneg R
  have hh := h.fluct_slice n ht
  have hb : ∀ᵐ x ∂BV R, ‖gap (e n) (F n) t x‖ ≤
      ∫ v, quadraticMoment (e n) (F n) t (x,v) := by
    filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod hn,
      ae_mono (show BV R ≤ volume from Measure.restrict_le_self) hh.int.prod_right_ae]
      with x hx hf' hq
    have hv : Measurable (fluct (e n) (F n) t x) := hh.meas.comp
      (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
    exact gap_le (h.positive n) hf' ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hq) hx
  have hg := hi.integral_prod_left.mono' hm.aestronglyMeasurable hb
  exact ⟨hg,(integral_mono_ae hg.norm hi.integral_prod_left hb).trans
    ((integral_prod _ hi).symm.trans_le he)⟩

/-- Local integrability of the current correction and decay of its L¹ norm. -/
theorem gap_limit (h : LerayEntropy.Family e F C) (hU : 0 ≤ U) (R : ℝ) :
    (∀ n, Integrable (Function.uncurry (gap (e n) (F n))) (box U R)) ∧
    Tendsto (fun n => ∫ z, ‖gap (e n) (F n) z.1 z.2‖ ∂box U R) atTop (𝓝 0) := by
  have hm (n) := gap_local_meas (h.solution n U hU) R
  have ht (n) : Integrable (fun _ => quadraticBound C R (e n))
      (volume.restrict (Icc 0 U)) := integrable_const _
  have he (n : ℕ) := Moments.integrate_bounds ((hm n).norm)
    (fun _ => norm_nonneg _) (ht n) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t hy
      exact ⟨(gap_slice h n hy.1 R).1.norm,(gap_slice h n hy.1 R).2⟩)
  refine ⟨fun n => (integrable_norm_iff (hm n)).mp (he n).1,?_⟩
  have hd := (h.quadratic_limit R).const_mul ((volume.restrict (Icc (0:ℝ) U)).real univ)
  rw [mul_zero] at hd
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hd
  exact (he n).2.trans_eq (by rw [integral_const,smul_eq_mul])

end BoltzmannBlowup.Fluid.LerayMicro.Physical
