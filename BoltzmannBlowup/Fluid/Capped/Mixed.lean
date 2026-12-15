module

public import BoltzmannBlowup.Fluid.Capped.Angle
public import BoltzmannBlowup.Conservation.Polar

/-!
# Mixed mass and supremum bound for the capped gain

The exchange of the partner velocity with an outgoing one cancels the angular
weight obtained for `eq:BE`. This yields global-in-time control for each fixed
positive cap in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open scoped ENNReal
open Gain

private theorem cancel_angle (v z : Vel) (σ : Metric.sphere (0 : Vel) 1)
    (h : ⟪σ.val, z - v⟫ < 0) (c : ℝ) :
    4 * ‖z - v‖ ^ 2 / ⟪σ.val, z - v⟫ ^ 2 *
      (c * angle v (z + (-(‖z - v‖ ^ 2) / ⟪σ.val, z - v⟫) • σ.val) z) = 4*c := by
  have hσ : ‖σ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hz : z ≠ v := by rintro rfl; simp at h
  have hb := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  let r := -(‖z - v‖ ^ 2) / ⟪σ.val, z - v⟫
  have hr : 0 < r := div_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity)) h
  have hn : ‖z + r • σ.val - z‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hσ, mul_one]
  have hne : z + r • σ.val ≠ z := sub_ne_zero.mp (norm_pos_iff.mp (hn.symm ▸ hr))
  rw [angle, ite_eq_right hne, hn]
  have := h.ne
  unfold r
  field_simp

private theorem angular_mass {f : Vel → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ z, 0 ≤ f z) (v : Vel) :
    IntegralBound collisionMeasure (fun p =>
      f (postW v p.1 p.2.val) * angle v (postV v p.1 p.2.val) (postW v p.1 p.2.val))
      (4 * mass f) := by
  let H := fun u z => ENNReal.ofReal (f z * angle v u z)
  have hm : Measurable (Function.uncurry H) := by
    unfold H Function.uncurry angle
    refine (Measurable.mul (hf.comp measurable_snd) ?_).ennreal_ofReal
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      measurable_const (by fun_prop)
  have hI : Integrable (fun z => 4 * f z) := hi.const_mul _
  have hn' (z : Vel) : 0 ≤ 4 * f z := mul_nonneg (by norm_num) (hn z)
  refine ⟨mul_nonneg (by norm_num) (integral_nonneg hn), ?_⟩
  simp only [abs_of_nonneg (mul_nonneg (hn _) (angle_nonneg _ _ _))]
  rw [mass, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn')]
  refine (carleman_disintegration v hm).trans_le (lintegral_mono fun z => ?_)
  calc
    carlemanFiber v H z ≤ ∫⁻ _σ, ENNReal.ofReal (4 * f z) ∂scattering := by
      apply lintegral_mono
      intro σ
      simp only [carlemanContribution, H]
      split
      · rename_i h
        rw [← ENNReal.ofReal_mul (by positivity), cancel_angle v z σ h]
      · exact bot_le
    _ = _ := by simp

/-- The absolute gain bound for twelve inverse velocity powers loses only
one factor of the local mass, absorbed by the cap. -/
theorem mixed_gain {f : Vel → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : Measurable f)
    (hi : Integrable f) (hn : ∀ q, 0 ≤ f q)
    (hf : ∀ q, f q ≤ B * bracket q ^ (-(12:ℝ))) (v : Vel) :
    Gain.Bound f f v (131072 * mass f * (B * bracket v ^ (-(12:ℝ)))) := by
  let G := fun p : CollisionSpace =>
    f (postW v p.1 p.2.val) * angle v (postV v p.1 p.2.val) (postW v p.1 p.2.val)
  have hG : Measurable G := by
    unfold G angle postV postW
    refine Measurable.mul (by fun_prop) (Measurable.ite
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const (by fun_prop))
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  have h := angular_mass hm hi hn v
  have hd : 0 ≤ 16384 * (B * bracket v ^ (-(12:ℝ))) := by have := bracket_pos v; positivity
  refine IntegralBound.enlarge (IntegralBound.dom (h.add (h.comp hp hG) hG) hd ?_)
    (le_of_eq (by ring))
  intro p
  change |f (postV v p.1 p.2.val) * f (postW v p.1 p.2.val)| ≤
    _ * (G p + G (p.1, -p.2))
  rw [abs_of_nonneg (mul_nonneg (hn _) (hn _))]
  have hV : postV v p.1 (-p.2).val = postW v p.1 p.2.val := by
    simp only [coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg]
  have hW : postW v p.1 (-p.2).val = postV v p.1 p.2.val := by
    simp only [coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
  simp only [G, hW, hV]
  exact angle_estimate hB hn hf v p

end BoltzmannBlowup.Fluid.Capped
