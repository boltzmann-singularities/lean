module

public import BoltzmannBlowup.Characteristics.GainLine
public import BoltzmannBlowup.Regularity.SharpWeights
public import BoltzmannBlowup.Regularity.Tame

/-!
# The characteristic estimate for weaker Gaussian weights

For Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`) the characteristic
estimate `eq:line` (2.2) is needed for the weight P. We prove it for
all Gaussian rates at least one quarter. We use relative velocities
throughout so that later phase differences act by translation.
The main estimates are `outgoing_integral`, `incoming_integral` and
`weight_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Schwartz

open Regular

/-- The weight P of §2.9, with an adjustable Gaussian rate. -/
def weight (k : Kernel) (c : ℝ) (z : Phase) : ℝ :=
  profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2)

/-- The weight used to normalise the estimates is positive. -/
theorem weight_pos (k : Kernel) (c : ℝ) (z : Phase) : 0 < weight k c z :=
  mul_pos (profile_pos ..) (Real.exp_pos _)

/-- A stronger Gaussian rate decreases the weight. -/
theorem weight_mono (k : Kernel) {c b : ℝ} (h : c ≤ b) (z : Phase) :
    weight k b z ≤ weight k c z :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))) (profile_pos ..).le

/-- The joint measure on relative velocities, scattering directions and time. -/
def lineMeasure (t : ℝ) : Measure (CollisionSpace × ℝ) :=
  collisionMeasure.prod (volume.restrict (Icc 0 t))

/-- The unsummed collision product along a free line. -/
def term (k : Kernel) (S : Split) (F : Field) (z : Phase) (q : CollisionSpace × ℝ) : ℝ :=
  multiplier k q.1 * pair S F F q.2 z q.1

/-- The angular integral left after the partner Gaussian has been integrated. -/
def angular (k : Kernel) (S : Split) (v : Vel) (p : CollisionSpace) : ℝ :=
  ‖p.1‖ ^ (k.γ - 1) * (profile k (v + S.left p) * profile k (v + S.right p)) / profile k v

private theorem angular_outgoing (k : Kernel) (v : Vel) (p : CollisionSpace) :
    angular k outgoing v p = angularWeight k v (v + p.1) p.2 := by
  have hv : v + postV 0 p.1 p.2 = postV v (v + p.1) p.2 := by
    unfold postV
    rw [sub_add_eq_sub_sub, sub_self]
    module
  have hw : v + postW 0 p.1 p.2 = postW v (v + p.1) p.2 := by
    unfold postW
    rw [sub_add_eq_sub_sub, sub_self]
    module
  simp only [angular, outgoing, hv, hw, angularWeight, sub_add_eq_sub_sub, sub_self,
    zero_sub, norm_neg]

/-- In relative coordinates the outgoing angular estimate is unchanged. -/
theorem outgoing_integral (k : Kernel) (v : Vel) :
    Integrable (angular k outgoing v) collisionMeasure ∧
    (∫ p, angular k outgoing v p ∂collisionMeasure) ≤ 2048 := by
  have hp := (measurePreserving_add_left volume v).prod (MeasurePreserving.id scattering)
  have he : MeasurableEmbedding (Prod.map (fun b => v + b) (id : Metric.sphere (0 : Vel) 1 → _)) :=
    (MeasurableEquiv.addLeft v).measurableEmbedding.prodMap MeasurableEmbedding.id
  obtain ⟨hi,h⟩ := angular_integral k v
  rw [show angular k outgoing v = fun p => angularWeight k v (v+p.1) p.2 from
    funext (angular_outgoing k v)]
  exact ⟨hp.integrable_comp_of_integrable hi,
    (hp.integral_comp he (fun p => angularWeight k v p.1 p.2)).trans_le h⟩

/-- For the incoming fields the angular estimate reduces to `eq:tail` (2.3). -/
theorem incoming_integral (k : Kernel) (v : Vel) :
    Integrable (angular k incoming v) collisionMeasure ∧
    (∫ p, angular k incoming v p ∂collisionMeasure) ≤ 64 := by
  let H := fun w : Vel => ‖v - w‖ ^ (k.γ - 1) * profile k w
  have he : angular k incoming v = fun p => H (v + p.1) := by
    funext p
    have hv := profile_pos k v
    simp only [angular, incoming, H, add_zero, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    field_simp
  have ht := loss_tail k v (M := 1) zero_lt_one
  rw [show {w : Vel | 1 ≤ bracket w} = univ from eq_univ_of_forall bracket_one,
    integrableOn_univ, setIntegral_univ, div_one] at ht
  rw [he]
  refine ⟨(ht.1.comp_add_left v).comp_fst scattering, ?_⟩
  change (∫ p : CollisionSpace, H (v+p.1) ∂(volume : Measure Vel).prod scattering) ≤ 64
  rw [integral_fun_fst (fun w => H (v+w)), integral_add_left_eq_self]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact ht.2.trans (by linarith only [Real.pi_le_four])

private theorem partner_integral {c : ℝ} (hc : 1/4 ≤ c) (t : ℝ) (z : Phase)
    (p : CollisionSpace) (hp : p.1 ≠ 0) :
    (∫ s in Icc (0 : ℝ) t, Real.exp (-c * partner s z p ^ 2)) ≤ 4 / ‖p.1‖ := by
  let a : ℝ := 1/2
  have ha : 0 < a := by unfold a; norm_num
  have h := gaussian_line_bound_on t (a • Y z) (a • p.1) (smul_ne_zero ha.ne' hp)
  rw [norm_smul, Real.norm_of_nonneg ha.le] at h
  have h₁ : Real.sqrt Real.pi / (a * ‖p.1‖) ≤ 4 / ‖p.1‖ := by
    have hv := norm_pos_iff.mpr hp
    rw [div_le_div_iff₀ (by positivity) hv]
    unfold a
    linarith only [mul_le_mul_of_nonneg_right SmallData.gaussian_factor.2 hv.le]
  refine le_trans ?_ (h.trans h₁)
  refine setIntegral_mono_of_nonneg (fun _ _ => (Real.exp_pos _).le) ?_
    (Continuous.integrableOn_Icc (by fun_prop))
  intro s _
  rw [smul_comm (1-s) a, ← smul_add, norm_smul, Real.norm_of_nonneg ha.le, mul_pow,
    Real.exp_le_exp]
  unfold partner a
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y z + (1-s) • p.1‖)]

private theorem weight_pair (k : Kernel) (S : Split) (c : ℝ) (z : Phase) (p : CollisionSpace)
    (s : ℝ) :
    pair S (fun _ => weight k c) (fun _ => weight k c) s z p =
      (profile k (z.2 + S.left p) * profile k (z.2 + S.right p)) *
        (Real.exp (-c * ‖Y z‖ ^ 2) * Real.exp (-c * partner s z p ^ 2)) := by
  unfold pair weight
  rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, S.focus]
  rfl

private theorem weight_partner (k : Kernel) (S : Split) {c : ℝ} (hc : 1/4 ≤ c)
    (t : ℝ) (z : Phase) (p : CollisionSpace) (hp : p.1 ≠ 0) :
    (∫ s in Icc (0 : ℝ) t, term k S (fun _ => weight k c) z (p,s)) ≤
      4 * weight k c z * angular k S z.2 p := by
  simp only [term, weight_pair, integral_const_mul]
  have h₁ := mul_le_mul_of_nonneg_left (partner_integral hc t z p hp)
    (Real.exp_pos (-c * ‖Y z‖ ^ 2)).le
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (profile_pos k (z.2 + S.left p)).le (profile_pos k (z.2 + S.right p)).le)
  refine (mul_le_mul_of_nonneg_left h₂ (speed_nonneg k p.1)).trans_eq ?_
  have hv := profile_pos k z.2
  have hn := norm_pos_iff.mpr hp
  rw [weight, angular, Real.rpow_sub_one hn.ne', speed]
  field_simp

/-- The line bound (2.2) for P, including absolute convergence on the product
space even when the slice at the focusing time needs separate treatment. -/
theorem weight_integral (k : Kernel) (S : Split) {c : ℝ} (hc : 1/4 ≤ c)
    (t : ℝ) (z : Phase) {A : ℝ}
    (hA : Integrable (angular k S z.2) collisionMeasure ∧
      (∫ p, angular k S z.2 p ∂collisionMeasure) ≤ A) :
    Integrable (term k S (fun _ => weight k c) z) (lineMeasure t) ∧
    (∫ q, term k S (fun _ => weight k c) z q ∂lineMeasure t) ≤
      4 * A * weight k c z := by
  have hcont : Continuous (term k S (fun _ => weight k c) z) := by
    have hl := S.left_cont
    have hr := S.right_cont
    have hm := (poly_multiplier k).cont
    have hb := (profile_contDiff k).continuous
    unfold term pair weight Y shift
    fun_prop
  have hn (q : CollisionSpace × ℝ) : 0 ≤ term k S (fun _ => weight k c) z q :=
    mul_nonneg (speed_nonneg k q.1.1) (mul_nonneg (weight_pos ..).le (weight_pos ..).le)
  obtain ⟨hi,_,h⟩ := line_integral_transfer_on t hcont.measurable hn
    (fun _ => hcont.comp (continuous_const.prodMk continuous_id))
    (hA.1.const_mul (4 * weight k c z))
    ((collision_ae_ne 0).mono fun p hp => weight_partner k S hc t z p hp)
  refine ⟨hi, ?_⟩
  rw [lineMeasure, integral_prod_symm _ hi]
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hA.2
    (mul_nonneg (by norm_num) (weight_pos k c z).le)).trans_eq (by ring))

end BoltzmannBlowup.Schwartz
