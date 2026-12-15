module

public import BoltzmannBlowup.Fluid.Conclusion.Zero
public import BoltzmannBlowup.Fluid.Perturb.Action

/-!
# The spatial derivative of the gain at zero velocity

The derivative estimate preceding `eq:diff` in §6 holds on the full open
pre-focusing slab. We first dominate the differentiated integrand by the
same polynomial collision integral as for the gain itself.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Gain Mild Perturb

variable {ε T U B A t : ℝ} {F : Gas}

private theorem gainZero_term_bound (h : SpatialBound ε T U B A F) (ht : t ∈ Icc 0 U)
    (hs : Differentiable ℝ (Function.uncurry (F t))) (x : Vel) (p : CollisionSpace) :
    ‖fderiv ℝ (fun y => QplusTerm (F t y) (F t y) 0 p) x‖ ≤
      (2056*A*B) * QplusTerm (fun u => bracket u ^ (-decayQ))
        (fun u => bracket u ^ (-decayQ)) 0 p := by
  let u := postV 0 p.1 p.2.val
  let z := postW 0 p.1 p.2.val
  let P (v : Vel) := bracket v ^ (-decayQ)
  have hB := h.pos
  have hA := hB.trans_le h.ge
  have hm (v) : |F t x v| ≤ 2*B*P v :=
    ((h.inc t ht x x).left.bound v).trans ((mul_le_mul_of_nonneg_left
      ((envelope_le_weight _ _ _ _ _).trans (weight_le _ _ _ _ _)) hB.le).trans_eq (by
        unfold P; ring))
  have hd (v) : ‖fderiv ℝ (fun y => F t y v) x‖ ≤ 514*A*P v :=
    (h.derivative ht x v).trans ((mul_le_mul_of_nonneg_left
      (weight_le _ _ _ _ _) (by positivity)).trans_eq (by unfold P; ring))
  change ‖fderiv ℝ (fun y => F t y u * F t y z) x‖ ≤ 2056*A*B*(P u*P z)
  rw [fderiv_fun_mul (spatial_differentiable hs u x) (spatial_differentiable hs z x)]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add
    (mul_le_mul (hm u) (hd z) (norm_nonneg _) ((abs_nonneg _).trans (hm u)))
    (mul_le_mul (hm z) (hd u) (norm_nonneg _) ((abs_nonneg _).trans (hm z)))).trans_eq
      (by ring)

/-- Uniform control of the actual spatial derivative of the gain at zero, up to
but excluding the singular time. -/
theorem gainZero_gradient (h : SpatialBound ε T U B A F) (hU : T ≤ U)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ x, DifferentiableAt ℝ (gainZero F t) x ∧
      ‖fderiv ℝ (gainZero F t) x‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := gainZero_increment h
  refine ⟨C,hC,fun t ht x => ?_⟩
  have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hU⟩
  refine ⟨?_, norm_fderiv_le_of_lip' ℝ hC.le (.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_sub_comm]; exact (hc t ht' x y).2)⟩
  obtain ⟨D,_,hd⟩ := polynomial_gain_zero (m := decayQ) (by norm_num [decayQ])
  let P (v : Vel) := bracket v ^ (-decayQ)
  have hm : Measurable P := by unfold P bracket; fun_prop
  have hi : Integrable (QplusTerm P P 0) collisionMeasure := hd.integrable hm hm
  let g (p : CollisionSpace) (y : Vel) := QplusTerm (F t y) (F t y) 0 p
  have htg (v : CollisionSpace → Vel) (hv : Continuous v) :
      Continuous (fun p : CollisionSpace × Vel => F t p.2 (v p.1)) :=
    (hs t ht).continuous.comp (show Continuous (fun p : CollisionSpace × Vel =>
      (p.2, v p.1)) by fun_prop)
  have hg : Continuous (Function.uncurry g) :=
    (htg (fun p => postV 0 p.1 p.2.val) (by unfold postV; fun_prop)).mul
      (htg (fun p => postW 0 p.1 p.2.val) (by unfold postW; fun_prop))
  have hm' : AEStronglyMeasurable (fun p => fderiv ℝ (g p) x) collisionMeasure :=
    ((measurable_fderiv_with_param ℝ hg).comp
      (show Measurable (fun p : CollisionSpace => (p,x)) by fun_prop)).aestronglyMeasurable
  have hp (y) := (h.inc t ht' y y).left
  have hB := h.pos
  have hv (v) : |F t x v| ≤ 2*B*P v :=
    ((hp x).bound v).trans ((mul_le_mul_of_nonneg_left
      ((envelope_le_weight _ _ _ _ _).trans (weight_le _ _ _ _ _)) hB.le).trans_eq (by
        unfold P; ring))
  have h₀ := (hd.dom (by positivity) (by positivity) hv hv).integrable
    (hp x).measurable (hp x).measurable
  have hdiff := (hs t ht).differentiable (by simp)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y p => g p y) (F' := fun y p => fderiv ℝ (g p) y)
    (Metric.ball_mem_nhds x zero_lt_one)
    (.of_forall fun y =>
      (measurable_term (hp y).measurable (hp y).measurable 0).aestronglyMeasurable)
    h₀ hm' (ae_of_all _ fun p y _ => gainZero_term_bound h ht' hdiff y p)
    (hi.const_mul (2056*A*B)) (ae_of_all _ fun p y _ =>
      ((spatial_differentiable hdiff (postV 0 p.1 p.2.val) y).mul
        (spatial_differentiable hdiff (postW 0 p.1 p.2.val) y)).hasFDerivAt)).differentiableAt

end BoltzmannBlowup.Fluid
