module

public import Boltzmann.Construction.Dissipation
public import Boltzmann.Construction.BarrierVelocity
public import Boltzmann.Uniqueness.Velocity

/-!
# The Taylor remainder controlled by increments of the top words

This is the segment estimate preceding `eq:cross` of §4. The frame is
resolved at the base point. At a nearby velocity the discrepancy of each
fixed direction from the corresponding field is vertical and costs one
additional factor of the relative displacement.

Equation (4.8) (`eq:cross`). See `field_segment`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry MeasureTheory
open scoped ContDiff

variable {t p M : ℝ} {h : Gas} {x v w q : Vel}

/-- Estimate on a fixed frame direction. Only the first derivatives of
the words of order N−1 are used. -/
private theorem field_fixed_direction (ht : t ∈ Icc (0 : ℝ) 2)
    (hh : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2))
    (hw : ‖w - v‖ ≤ L x v / 16) (hM : 0 ≤ M)
    (hb : ∀ Z : TransportField, |Z.act h t x w| ≤ M) (Z : TransportField) :
    |fderiv ℝ (fun z : Vel × Vel => h t z.1 z.2) (x, w) (Z.dir t (x, v)) -
      Z.act h t x v| ≤ 192 * ‖w-v‖ / L x v * M + |Z.act h t x w - Z.act h t x v| := by
  have hL := L_pos x v
  have he := Z.dir_add_vertical t 1 x v (w - v)
  rw [one_smul, one_smul, add_sub_cancel] at he
  refine (abs_sub_le _ (Z.act h t x w) _).trans (add_le_add_left ?_ _)
  rw [abs_sub_comm, TransportField.act, he, map_add, add_sub_cancel_left,
    ← fderiv_velocity_eq_phase hh]
  refine (velocity_derivative_of_words ht hh hw hM hb _).trans ?_
  gcongr ?_ / _ * _
  linarith only [Z.norm_vertical (w - v)]

private theorem field_derivative_increment (ht : t ∈ Icc (0 : ℝ) 2)
    (hh : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2))
    (hw : ‖w - v‖ ≤ L x v / 16) (hM : 0 ≤ M)
    (hb : ∀ Z : TransportField, |Z.act h t x w| ≤ M)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ Z : TransportField, |Z.act h t x w - Z.act h t x v| ≤ D) (q : Vel) :
    |fderiv ℝ (h t x) w q - fderiv ℝ (h t x) v q| ≤
      48 * ‖q‖ / L x v * (192 * ‖w-v‖ / L x v * M + D) := by
  have hL := L_pos x v
  obtain ⟨c, hc, h'⟩ := exists_velocity_representation ht x v q
  rw [fderiv_velocity_eq_phase hh, fderiv_velocity_eq_phase hh, ← hc, map_sum,
    map_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro Z _
  rw [map_smul, map_smul, ← smul_sub, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((field_fixed_direction ht hh hw hM hb Z).trans (add_le_add_right (hd Z) _))
    (abs_nonneg _)

/-- The geometric error in changing the frame contributes quadratically
to the Taylor remainder. -/
private def segmentConstant (p : ℝ) := 48 + 48 * 192 * localWeightBound p

private theorem segmentConstant_ge (p : ℝ) : 48 ≤ segmentConstant p := by
  unfold segmentConstant localWeightBound
  exact le_add_of_nonneg_right (by positivity)

variable {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ}

private theorem segment_pointwise (hp : 0 ≤ p) (hM : 0 < M) (ht : t ∈ Icc (0:ℝ) 2)
    (hh : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2))
    (hb : ∀ Z : TransportField, ∀ w, |Z.act h t x w| ≤ M * W p t x w)
    (hd : ∀ Z : TransportField, ∀ w, |Z.act h t x w - Z.act h t x v| ≤ ‖pack G w - pack G v‖)
    (hq : ‖q‖ ≤ L x v / 16) (hw : ‖w-v‖ ≤ ‖q‖) :
    |fderiv ℝ (h t x) w q - fderiv ℝ (h t x) v q| ≤
      segmentConstant p * M * W p t x v * (‖q‖ / L x v)^2 +
      ‖q‖ / L x v * (segmentConstant p * ‖pack G w - pack G v‖) := by
  have hL := L_pos x v
  have hW := W_pos p t x v
  have hK : 0 < localWeightBound p := by unfold localWeightBound; positivity
  have ht' : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₁ (Z : TransportField) :
      |Z.act h t x w| ≤ M * (localWeightBound p * W p t x v) :=
    (hb Z w).trans (mul_le_mul_of_nonneg_left (W_small_jump hp ht' (hw.trans hq)) hM.le)
  refine (field_derivative_increment ht hh (hw.trans hq) (by positivity) h₁
    (norm_nonneg _) (fun Z => hd Z w) q).trans ?_
  calc
    _ ≤ 48 * ‖q‖ / L x v * (192 * ‖q‖ / L x v * (M * (localWeightBound p * W p t x v)) +
          ‖pack G w - pack G v‖) := by gcongr
    _ = 48 * 192 * localWeightBound p * M * W p t x v * (‖q‖ / L x v)^2 +
          ‖q‖ / L x v * (48 * ‖pack G w - pack G v‖) := by ring
    _ ≤ _ := by
      have h₂ : 48 * 192 * localWeightBound p ≤ segmentConstant p :=
        le_add_of_nonneg_left (by norm_num)
      have h₃ := segmentConstant_ge p
      gcongr

private theorem real_segment {F F' D : ℝ → ℝ} {A B : ℝ}
    (hd : ∀ a, HasDerivAt F (F' a) a) (hF : Continuous F') (hD : Continuous D)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, |F' a| ≤ A + B * D a) :
    |F 1 - F 0| ≤ A + B * ∫ a in Ioc (0 : ℝ) 1, D a := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a)
    (hF.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  rw [← he, ← Real.norm_eq_abs]
  have hA : IntegrableOn (fun _ => A) (Ioc (0 : ℝ) 1) volume := continuous_const.integrableOn_Ioc
  have hB : IntegrableOn (fun a => B * D a) (Ioc (0 : ℝ) 1) volume :=
    (continuous_const.mul hD).integrableOn_Ioc
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ a in Ioc (0 : ℝ) 1, A + B * D a := by
      exact setIntegral_mono_on hF.norm.integrableOn_Ioc (hA.add hB) measurableSet_Ioc
        (fun a ha => by rw [Real.norm_eq_abs]; exact hb a ha)
    _ = _ := by
      rw [integral_add hA hB, setIntegral_const, Real.volume_real_Ioc,
        sub_zero, max_eq_left zero_le_one, one_smul, integral_const_mul]

/-- Segment estimate for the factor of order N−1 in §4. The leading
linear part is removed before estimating the difference by the increments
of the word vector of order N. -/
theorem field_segment {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ} {M t : ℝ}
      {h : Gas} {x v q : Vel}, 0 < M → t ∈ Icc (0:ℝ) 2 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ i, Continuous (G i)) →
      (∀ Z : TransportField, ∀ w, |Z.act h t x w| ≤ M * W p t x w) →
      (∀ Z : TransportField, ∀ w, |Z.act h t x w - Z.act h t x v| ≤ ‖pack G w - pack G v‖) →
      ‖q‖ ≤ L x v / 16 →
      |h t x (v+q) - h t x v - fderiv ℝ (h t x) v q| ≤
        C * M * W p t x v * (‖q‖ / L x v)^2 +
        (‖q‖ / L x v) * ∫ a in Ioc (0:ℝ) 1, C * ‖pack G (v + a • q) - pack G v‖ := by
  refine ⟨segmentConstant p, lt_of_lt_of_le (by norm_num) (segmentConstant_ge p), ?_⟩
  intro ι _ G M t h x v q hM ht hh hG hb hd hq
  let F (a : ℝ) := h t x (v + a • q) - a * fderiv ℝ (h t x) v q
  let F' (a : ℝ) := fderiv ℝ (h t x) (v + a • q) q - fderiv ℝ (h t x) v q
  have hv : ContDiff ℝ ∞ (h t x) :=
    hh.comp (show ContDiff ℝ ∞ (fun w : Vel => (x, w)) by fun_prop)
  have hder (a : ℝ) : HasDerivAt F (F' a) a := by
    have h₁ : HasDerivAt (fun b : ℝ => v + b • q) q a := by
      simpa using ((hasDerivAt_id' a).smul_const q).const_add v
    have h₂ := ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a h₁)
    simpa only [one_mul] using! h₂.sub ((hasDerivAt_id' a).mul_const (fderiv ℝ (h t x) v q))
  have hcont : Continuous F' := by
    have h₁ := hv.continuous_fderiv (by simp)
    unfold F'
    fun_prop
  have hcontG : Continuous (fun a : ℝ => segmentConstant p * ‖pack G (v + a • q) - pack G v‖) := by
    have h₁ := continuous_pack hG
    fun_prop
  rw [show h t x (v+q) - h t x v - fderiv ℝ (h t x) v q = F 1 - F 0 by
    simp only [F, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring]
  refine real_segment hder hcont hcontG ?_
  intro a ha
  apply segment_pointwise hp hM ht hh hb hd hq
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ha.2

end Boltzmann
