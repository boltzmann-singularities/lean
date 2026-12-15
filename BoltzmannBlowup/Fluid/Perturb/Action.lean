module

public import BoltzmannBlowup.Fluid.Perturb.Lipschitz
public import BoltzmannBlowup.Fluid.Mild.Local
public import BoltzmannBlowup.Fluid.Classical.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spatial differentiation of the flight integral

To differentiate `eq:split` on any shorter interval we use the local
moment bounds, then the integrable Lipschitz constant of the density.
The derivative of the integrated density is uniformly bounded up to T.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B C t : ℝ} {F : Gas}

private theorem jet_bound (h : Classical.Regularity ε T F) (ht : t ∈ Ico 0 T)
    (m : ℕ) (R : ℝ) :
    ∃ b : Vel → ℝ, Integrable b ∧ ∀ x v, ‖x‖ ≤ R → ‖Classical.jet m F t (x,v)‖ ≤ b v := by
  obtain ⟨b,hb,hb'⟩ := h.moments m t ht R
  exact ⟨b,hb,fun x v hx => (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (bracket_one v))).trans (hb' t (right_mem_Icc.mpr ht.1) x v hx)⟩

/-- The density is differentiable on each pre-focusing slice. -/
theorem density_differentiable (h : Classical.Regularity ε T F) (ht : t ∈ Ico 0 T) :
    Differentiable ℝ (rho F t) := by
  intro x
  have hc := h.phase t ht
  have hd := hc.differentiable (by simp)
  obtain ⟨a,ha,ha'⟩ := jet_bound h ht 0 ‖x‖
  obtain ⟨b,hb,hb'⟩ := jet_bound h ht 1 (‖x‖+1)
  have hm (y : Vel) : AEStronglyMeasurable (F t y) volume :=
    (hc.continuous.comp (show Continuous (fun v : Vel => (y,v)) by fun_prop)).aestronglyMeasurable
  have hi : Integrable (F t x) :=
    ha.mono' (hm x) (.of_forall fun v => by
      simpa only [Classical.jet, norm_iteratedFDeriv_zero, Function.uncurry_apply_pair] using
        ha' x v le_rfl)
  let g := fun v y => F t y v
  have hg : Continuous (Function.uncurry g) := hc.continuous.comp continuous_swap
  have hm' : AEStronglyMeasurable (fun v => fderiv ℝ (g v) x) volume :=
    ((measurable_fderiv_with_param ℝ hg).comp
      (show Measurable (fun v : Vel => (v,x)) by fun_prop)).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y v => fderiv ℝ (g v) y) (Metric.ball_mem_nhds x zero_lt_one)
    (.of_forall hm) hi hm' ?_ hb ?_).differentiableAt
  · refine ae_of_all _ fun v y hy => ?_
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      rw [Metric.mem_ball,dist_eq_norm] at hy
      linarith [norm_le_norm_sub_add y x]
    refine (spatial_le_phase hd y v).trans ?_
    simpa only [Classical.jet, norm_iteratedFDeriv_one] using hb' y v hy'
  · exact ae_of_all _ fun v y _ => (spatial_differentiable hd v y).hasFDerivAt

private theorem integral_derivative {t : ℝ} (ht : 0 ≤ t) {f : ℝ → Vel → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc 0 t ×ˢ univ))
    (hd : ∀ s ∈ Icc 0 t, Differentiable ℝ (f s))
    {b : ℝ → ℝ} (hb : IntegrableOn b (Icc 0 t))
    (hl : ∀ s ∈ Icc 0 t, ∀ x y, |f s y - f s x| ≤ b s * ‖y-x‖) (x : Vel) :
    DifferentiableAt ℝ (fun y => ∫ s in Icc 0 t, f s y) x ∧
    ‖fderiv ℝ (fun y => ∫ s in Icc 0 t, f s y) x‖ ≤ ∫ s in Icc 0 t, b s := by
  let g := fun s => f (max 0 (min s t))
  have hg : Continuous (Function.uncurry g) :=
    hc.comp_continuous (f := fun z : ℝ × Vel => (max 0 (min z.1 t), z.2)) (by fun_prop)
      (fun _ => ⟨⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩,trivial⟩)
  have hmc (y) : ContinuousOn (fun s => f s y) (Icc 0 t) :=
    hc.comp (f := fun s => (s,y)) (by fun_prop) (fun _ hs => ⟨hs,trivial⟩)
  have hm : AEStronglyMeasurable (fun s => fderiv ℝ (f s) x) (volume.restrict (Icc 0 t)) := by
    have m := (measurable_fderiv_with_param ℝ hg).comp
      (show Measurable (fun s : ℝ => (s,x)) by fun_prop)
    refine m.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Function.comp_apply, g, min_eq_left hs.2, max_eq_right hs.1]
  have he := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := fun y s => f s y)
    (x₀ := x) univ_mem (fun y _ => (hmc y).aestronglyMeasurable measurableSet_Icc)
    (hmc x).integrableOn_Icc hm
    ((ae_restrict_mem measurableSet_Icc).mono (fun s hs y _ => by
      rw [Real.norm_eq_abs]; exact hl _ hs x y)) hb
    ((ae_restrict_mem measurableSet_Icc).mono (fun s hs => (hd s hs x).hasFDerivAt))
  refine ⟨he.2.differentiableAt, ?_⟩
  rw [he.2.fderiv]
  refine norm_integral_le_of_norm_le hb ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs' : 0 ≤ b s := by
    have h₁ := (abs_nonneg _).trans (hl _ hs 0 (axis 0))
    simpa [axis] using h₁
  exact norm_fderiv_le_of_lip' ℝ hs' (.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hl _ hs x y)

/-- Differentiability and a uniform bound for the derivative of the total absorption. -/
theorem action_derivative (hε : 0 < ε) (hB : 0 ≤ B) (hT : 0 < T) (hU : T ≤ U)
    (hF : Solution ε T U B F) (hr : Classical.Regularity ε T F) (h : Terms T U C F) :
    ∃ D > (0:ℝ), ∀ t ∈ Ico 0 T, ∀ x v,
      DifferentiableAt ℝ (fun y => action ε F t y v) x ∧
      ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ D := by
  obtain ⟨D,hD,hd⟩ := timeWeight_uniform
  have hC := h.pos
  refine ⟨C*(T+D), by positivity, fun t ht x v => ?_⟩
  let f := fun s y => rho F s (freeX ε (s-t) y v)
  have hsub (s) (hs : s ∈ Icc 0 t) : s ∈ Ico 0 T := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hsub' (s) (hs : s ∈ Icc 0 t) : s ∈ regularTimes T U :=
    ⟨⟨hs.1,(hsub s hs).2.le.trans hU⟩,(hsub s hs).2.ne⟩
  have hρ := (hF.weighted.localTail hε hB).density (by norm_num) hF.weighted.joint
  have hc : ContinuousOn (Function.uncurry f) (Icc 0 t ×ˢ univ) :=
    ContinuousOn.comp hρ (f := fun z : ℝ × Vel => (z.1, freeX ε (z.1-t) z.2 v, v))
      (by unfold freeX; fun_prop) (fun z hz => ⟨hsub' _ hz.1,trivial⟩)
  have hdif (s) (hs : s ∈ Icc 0 t) : Differentiable ℝ (f s) :=
    (density_differentiable hr (hsub s hs)).comp (show Differentiable ℝ
      (fun y => freeX ε (s-t) y v) by unfold freeX; fun_prop)
  have hl (s) (hs : s ∈ Icc 0 t) (y z) :
      |f s z - f s y| ≤ C * timeWeight T s * ‖z-y‖ := by
    have hh := h.density s (hsub' _ hs) (freeX ε (s-t) z v) (freeX ε (s-t) y v)
    rwa [freeX, freeX, add_sub_add_right_eq_sub, norm_sub_rev] at hh
  obtain ⟨hf,hh⟩ := integral_derivative ht.1 hc hdif ((integrableOn_timeWeight T 0 t).const_mul C)
    hl x
  refine ⟨hf,hh.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hd T 0 t ht.1).abs_le).trans
    (by rw [sub_zero]; exact add_le_add_left ht.2.le _)) hC.le

end BoltzmannBlowup.Fluid.Perturb
