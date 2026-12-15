module

public import BoltzmannBlowup.Fluid.UniformMoment.Pair
public import BoltzmannBlowup.Fluid.Current.Moments

/-!
# Spatial product rule for the collision operator

For the differential estimate immediately above `eq:integrated`
in Section 5, `dx_source` gives the exact pointwise derivative of
the signed collision operator. Both differentiated gain terms are
absolutely integrable and equal after angular reflection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T t : ℝ} {F : Gas}

private theorem mixed_integrable {C : ℝ} {f g : Vel → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ w, ‖f w‖ ≤ C * (bracket w ^ 4)⁻¹)
    (h₂ : ∀ w, ‖g w‖ ≤ C * (bracket w ^ 4)⁻¹) (v : Vel) :
    Integrable (QplusTerm f g v) collisionMeasure := by
  have hc : Continuous (QplusTerm f g v) :=
    (hf.comp ((Classical.continuous_first true).comp
      (continuous_const.prodMk continuous_id))).mul
      (hg.comp ((Classical.continuous_second true).comp
        (continuous_const.prodMk continuous_id)))
  refine (Classical.tail_integrable.const_mul (C ^ 2)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [QplusTerm, norm_mul]
  refine (mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) ((norm_nonneg _).trans (h₁ _))).trans ?_
  rw [mul_mul_mul_comm C _ C, ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa only [pow_zero, inv_one, one_mul, Classical.first, Classical.second, ite_true]
    using Classical.inverse_product true v p 0

private theorem gain_terms (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (i : Fin 3) (x v : Vel) :
    Integrable (QplusTerm (F t x) (Pulse.dx F i t x) v) collisionMeasure ∧
    Integrable (QplusTerm (Pulse.dx F i t x) (F t x) v) collisionMeasure := by
  obtain ⟨C,hC⟩ := local_decay hε h ht 1 ‖x‖
  have hf : Continuous (F t x) :=
    (h.phase t ht).continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (Pulse.dx F i t x) :=
    (dx_continuous (h.phase t ht) i).comp (continuous_const.prodMk continuous_id)
  have ha (w) : ‖F t x w‖ ≤ C * (bracket w ^ 4)⁻¹ := by
    simpa only [norm_iteratedFDeriv_zero] using hC 0 (by decide) x w le_rfl
  have hb (w) : ‖Pulse.dx F i t x w‖ ≤ C * (bracket w ^ 4)⁻¹ := by
    refine (Perturb.abs_axis_le x i).trans ?_
    simpa only [norm_iteratedFDeriv_one] using hC 1 le_rfl x w le_rfl
  exact ⟨mixed_integrable hf hd ha hb v, mixed_integrable hd hf hb ha v⟩

/-- Coordinate differentiation of the gain gives the two mixed gains. -/
theorem dx_gain (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (i : Fin 3) (x v : Vel) :
    fderiv ℝ (fun y => Qplus (F t y) (F t y) v) x (axis i) =
      Qplus (F t x) (Pulse.dx F i t x) v + Qplus (Pulse.dx F i t x) (F t x) v := by
  have hd := pair_domination hε h ht true v
  have he := iteratedFDeriv_one_apply (𝕜 := ℝ)
    (f := fun y => ∫ p, Classical.term true (F t y) v p ∂collisionMeasure)
    (x := x) (fun _ => axis i)
  rw [hd.formula 1, ContinuousMultilinearMap.integral_apply (hd.integrable 1 x)] at he
  have hi := gain_terms hε h ht i x v
  unfold Qplus
  rw [← integral_add hi.1 hi.2]
  refine he.symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  simp only [iteratedFDeriv_one_apply, Classical.term, Classical.first, Classical.second, ite_true, QplusTerm,
    fderiv_fun_mul (space_differentiable (h.phase t ht) x _)
      (space_differentiable (h.phase t ht) x _), smul_apply, add_apply, smul_eq_mul, Pulse.dx]
  ring

/-- The collision product rule on the full gas at every pre-focusing
time, position and velocity. -/
theorem dx_source (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (i : Fin 3) (x v : Vel) :
    Pulse.dx (Classical.source F) i t x v = 2 * Q (Pulse.dx F i t x) (F t x) v := by
  have hs := Current.classical_slice h ht
  have hf := space_differentiable (h.phase t ht) x v
  have hg : DifferentiableAt ℝ (fun y => Qplus (F t y) (F t y) v) x :=
    (pair_domination hε h ht true v).contDiff.differentiable (by simp) x
  have hr := hs.rho_smooth.differentiable (by simp) x
  have he : (fun y => Classical.source F t y v) =
      (fun y => Qplus (F t y) (F t y) v) - (fun y => F t y v) * rho F t :=
    funext fun y => Mild.Q_self _ _
  rw [Pulse.dx, he, fderiv_sub hg (hf.mul hr), fderiv_mul hf hr,
    sub_apply, add_apply, smul_apply, smul_apply, hs.rho_derivative, dx_gain hε h ht,
    Mild.Qplus_comm (F t x), Q]
  simp only [rho, mass, smul_eq_mul, Pulse.dx]
  ring

end BoltzmannBlowup.Fluid.UniformMoment
