module

public import BoltzmannBlowup.Moment.Partner
public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Mild.Map

/-!
# Supremum estimate for the gain on characteristics

For `eq:moment`, §2.9, the factor at the larger outgoing bracket is
bounded by the previous supremum, and the other by its Gaussian
envelope. Use the antipodal scattering symmetry on the complementary
region. `GasBall.integratedGain_moment_le` gives a single majorant
independent of time and position before the velocity integration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- Gain contribution at a fixed incoming partner and scattering direction,
integrated over the time segment of the free line with weight V^γ. -/
def lineMomentGain (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) (z : CollisionSpace) : ℝ≥0∞ :=
  ∫⁻ u in Icc (0 : ℝ) t, ENNReal.ofReal (bracket v ^ k.γ) * ENNReal.ofReal
    (gainTerm k (f u (flight t u x v)) (f u (flight t u x v)) v z)

private theorem GasBall.lineMomentGain_faster (hf : GasBall k (2 * d) f)
    (t : ℝ) (x v : Vel) (z : CollisionSpace) (hz : z.1 ≠ v)
    (hs : bracket (postW v z.1 z.2.val) ≤ bracket (postV v z.1 z.2.val)) :
    lineMomentGain k f t x v z ≤
      16 * ENNReal.ofReal d * momentKernel k (futureSup f) v z := by
  let a := postV v z.1 z.2.val
  let b := postW v z.1 z.2.val
  let W := fun u : ℝ => ENNReal.ofReal (Real.exp (-‖focusY u (flight t u x v) b‖ ^ 2))
  let c := ENNReal.ofReal (bracket v ^ k.γ) * futureSup f a *
    ENNReal.ofReal (2 * d * profile k b)
  have hm : Measurable W := by unfold W focusY flight; fun_prop
  have h : lineMomentGain k f t x v z ≤ c * (ENNReal.ofReal (‖v - z.1‖ ^ k.γ) *
      ∫⁻ u in Icc (0 : ℝ) t, W u) := by
    rw [lineMomentGain, ← mul_assoc, ← lintegral_const_mul _ hm]
    refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
    let y := flight t u x v
    have hW : ENNReal.ofReal (f u y b) ≤ ENNReal.ofReal (2 * d * profile k b) * W u := by
      refine (ENNReal.ofReal_le_ofReal (hf.le u y b)).trans_eq ?_
      rw [envelope, ← mul_assoc, ENNReal.ofReal_mul
        (mul_nonneg hf.radius_nonneg (profile_pos k b).le)]
    rw [gainTerm, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_mul (hf.nonneg _ _ _)]
    refine (mul_le_mul_right (mul_le_mul_right
      (mul_le_mul' (le_futureSup f hu.1 y a) hW) _) _).trans_eq ?_
    unfold c
    ring
  have hu : ‖z.2.val‖ = 1 := norm_eq_of_mem_sphere _
  have hc := mul_le_mul_left (mul_le_mul_left (moment_weight_le k v z.1 z.2.val hu hs)
    (futureSup f a)) (ENNReal.ofReal (2 * d * profile k b))
  refine h.trans ((mul_le_mul' hc (moment_gaussian_factor k t x v z.1 z.2.val hz)).trans_eq ?_)
  simp only [momentKernel, momentDensity, collision_relative, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul hf.radius_nonneg,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), a, b]
  ring

private theorem lineMomentGain_neg (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel)
    (z : CollisionSpace) :
    lineMomentGain k f t x v (z.1, -z.2) = lineMomentGain k f t x v z := by
  refine lintegral_congr fun u => ?_
  simp only [gainTerm, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
  rw [mul_comm (f u _ _)]

/-- At every non-diagonal pair we can choose the larger outgoing bracket.
The two possible choices lead to terms exchanged by the antipodal map. -/
theorem GasBall.lineMomentGain_le (hf : GasBall k (2 * d) f)
    (t : ℝ) (x v : Vel) (z : CollisionSpace) (hz : z.1 ≠ v) :
    lineMomentGain k f t x v z ≤ 16 * ENNReal.ofReal d *
      (momentKernel k (futureSup f) v z + momentKernel k (futureSup f) v (z.1, -z.2)) := by
  rcases le_total (bracket (postW v z.1 z.2.val)) (bracket (postV v z.1 z.2.val)) with h | h
  · exact (hf.lineMomentGain_faster t x v z hz h).trans
      (mul_le_mul_right le_self_add _)
  · have he : bracket (postW v z.1 (-z.2).val) ≤ bracket (postV v z.1 (-z.2).val) := by
      simpa only [coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg] using h
    rw [← lineMomentGain_neg k f t x v z]
    exact (hf.lineMomentGain_faster t x v (z.1,-z.2) hz he).trans
      (mul_le_mul_right le_add_self _)

private theorem GasBall.integratedGain_le_lineMoment (hf : GasBall k (2 * d) f)
    (t : ℝ) (x v : Vel) :
    ENNReal.ofReal (bracket v ^ k.γ) * ENNReal.ofReal (integratedGain k f t x v) ≤
      ∫⁻ z, lineMomentGain k f t x v z ∂collisionMeasure := by
  have hm : Measurable (fun p : ℝ × CollisionSpace => ENNReal.ofReal (bracket v ^ k.γ) *
      ENNReal.ofReal (gainTerm k (f p.1 (flight t p.1 x v))
        (f p.1 (flight t p.1 x v)) v p.2)) := by
    exact measurable_const.mul ((gainTerm_measurable k hf.1 hf.1).comp
      (show Measurable (fun p : ℝ × CollisionSpace =>
        ((p.1,flight t p.1 x v,v),p.2)) by unfold flight; fun_prop)).ennreal_ofReal
  refine (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (hf.integratedGain_le_on t le_rfl x v)) _).trans_eq ?_
  unfold lineMomentGain
  rw [← lintegral_lintegral_swap hm.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (hf.gain_line_integrable_on t t x v).integrable
      (ae_of_all _ fun u => hf.gain_nonneg u _ _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have hn (z : CollisionSpace) : 0 ≤
      gainTerm k (f u (flight t u x v)) (f u (flight t u x v)) v z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hf.nonneg _ _ _) (hf.nonneg _ _ _))
  rw [gain, ofReal_integral_eq_lintegral_ofReal (hf.gain_integrable u _ v)
    (ae_of_all _ hn), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem lintegral_antipodal_sum {H : CollisionSpace → ℝ≥0∞} (hM : Measurable H) :
    (∫⁻ z, H z + H (z.1,-z.2) ∂collisionMeasure) = 2 * ∫⁻ z, H z ∂collisionMeasure := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  have he : (∫⁻ z : CollisionSpace, H (z.1,-z.2) ∂collisionMeasure) =
      ∫⁻ z, H z ∂collisionMeasure := hp.lintegral_comp hM
  rw [lintegral_add_left hM, he, two_mul]

/-- Dropping the damping in `eq:map`, the integrated gain at any time and
position has a majorant depending only on the incoming velocity. -/
theorem GasBall.integratedGain_moment_le (hf : GasBall k (2 * d) f)
    (hm : Measurable (futureSup f)) (t : ℝ) (x v : Vel) :
    ENNReal.ofReal (bracket v ^ k.γ) * ENNReal.ofReal (integratedGain k f t x v) ≤
      32 * ENNReal.ofReal d * ∫⁻ z, momentKernel k (futureSup f) v z ∂collisionMeasure := by
  have hM := (momentKernel_measurable k hm).comp
    (show Measurable (fun z : CollisionSpace => (v,z)) by fun_prop)
  simp only [Function.comp_def, Function.uncurry] at hM
  refine (hf.integratedGain_le_lineMoment t x v).trans
    ((lintegral_mono_ae ((collision_ae_ne v).mono fun z hz =>
      hf.lineMomentGain_le t x v z hz)).trans_eq ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top),
    lintegral_antipodal_sum hM]
  ring

end BoltzmannBlowup
