module

public import BoltzmannBlowup.Fluid.GainCompact.Angle

/-!
# Absolute mass estimates for the gain

In Remark 4 after `sec:conclude`, the gain is compared with the
gain on truncated data. Velocity L¹ bounds suffice for this
comparison, with no continuity assumption on a representative.
The main declarations are `gain_lipschitz` and `gain_lipschitz_of_mass`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GainCompact

open Energy

variable {f g : Vel → ℝ}

/-- The gain is bounded from L¹ × L¹ to L¹, with constant one. -/
theorem gain_norm (hf : Integrable f) (hg : Integrable g) :
    (∫ v, |Qplus f g v|) ≤ (∫ v, |f v|) * (∫ v, |g v|) := by
  let P (q : Vel × Vel) := |f q.1| * |g q.2|
  have hi : Integrable P (volume.prod volume) := hf.abs.mul_prod hg.abs
  have hu := after_preserving.integrable_comp_of_integrable hi
  have hm : AEStronglyMeasurable P (collisionVolume.map afterPair) := by
    rw [after_preserving.map_eq]
    exact hi.aestronglyMeasurable
  calc
    _ ≤ ∫ v, ∫ p, P (afterPair (v,p)) ∂collisionMeasure := by
      apply integral_mono (integrable_gain hf hg).abs hu.integral_prod_left
      intro v
      refine abs_integral_le_integral_abs.trans_eq ?_
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      exact abs_mul _ _
    _ = ∫ p, P (afterPair p) ∂collisionVolume := (integral_prod _ hu).symm
    _ = ∫ q, P q ∂volume.prod volume := by
      rw [← integral_map after_preserving.measurable.aemeasurable hm, after_preserving.map_eq]
    _ = _ := integral_prod_mul (fun v => |f v|) (fun v => |g v|)

/-- Local Lipschitz inequality for the gain on the diagonal. -/
theorem gain_lipschitz (hf : Integrable f) (hg : Integrable g) :
    (∫ v, |Qplus f f v - Qplus g g v|) ≤
      (∫ v, |f v - g v|) * ((∫ v, |f v|) + ∫ v, |g v|) := by
  have he : (∫ v, |Qplus f f v - Qplus g g v|) =
      ∫ v, |Qplus (f - g) (f + g) v| := by
    apply integral_congr_ae
    filter_upwards [Moments.gain_int_ae hf hf, Moments.gain_int_ae hg hg,
      Moments.gain_int_ae hf hg, Moments.gain_int_ae hg hf] with v hff hgg hfg hgf
    rw [Mild.Qplus_difference hff hgg hfg hgf]
  rw [he]
  refine (gain_norm (hf.sub hg) (hf.add hg)).trans
    (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => abs_nonneg _))
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) fun _ => abs_add_le _ _

/-- A bounded velocity mass for each input gives a usable Lipschitz constant. -/
theorem gain_lipschitz_of_mass (hf : Integrable f) (hg : Integrable g)
    {L : ℝ} (hL : (∫ v, |f v|) ≤ L) (hL' : (∫ v, |g v|) ≤ L) :
    (∫ v, |Qplus f f v - Qplus g g v|) ≤ 2 * L * ∫ v, |f v - g v| := by
  rw [mul_comm (2 * L), two_mul]
  exact (gain_lipschitz hf hg).trans
    (mul_le_mul_of_nonneg_left (add_le_add hL hL') (integral_nonneg fun _ => abs_nonneg _))

end BoltzmannBlowup.Fluid.GainCompact
