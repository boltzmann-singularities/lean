module

public import BoltzmannSoft.Regularity.Geometry
public import BoltzmannSoft.Angular.Normalisation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The singular kernel and the partner Gaussian

For §2.4, `eq:product` (2.8), `partner_integral` bounds the integral of
the remaining Gaussian against the true cross section on every closed
slab before time one. The proof first integrates out the direction.
On the unit ball one uses γ > −3, and on the complement γ < 0.
This also gives local domination for differentiating in time. The
constant in `partner_integral_uniform` is independent of the angular law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric

namespace BoltzmannSoft.Regular

/-- The relative integration variable is w − v. Evenness of the
symmetrised angular factor allows either sign of that velocity. -/
def multiplier (k : Kernel) (p : CollisionSpace) : ℝ :=
  collisionWeight k p.1 p.2

/-- Reversal of the relative velocity leaves the weight unchanged. -/
theorem collisionWeight_neg (k : Kernel) (w : Vel) (σ : Dir) :
    collisionWeight k (-w) σ = collisionWeight k w σ := by
  simp only [collisionWeight, angularWeight, norm_neg, smul_neg, inner_neg_left, k.b_even]

/-- Positivity of the cross section in relative coordinates. -/
theorem multiplier_nonneg (k : Kernel) (p : CollisionSpace) : 0 ≤ multiplier k p :=
  collisionWeight_nonneg ..

/-- The cross section is measurable even for a merely measurable angular cutoff. -/
theorem measurable_multiplier (k : Kernel) : Measurable (multiplier k) :=
  measurable_collisionWeight k

/-- An incoming integrand with no angular dependence except for the
cross section reduces to its speed-weighted velocity integral. -/
theorem integral_multiplier (k : Kernel) (g : Vel → ℝ)
    (hi : Integrable (fun p => multiplier k p * g p.1) collisionMeasure) :
    (∫ p, multiplier k p * g p.1 ∂collisionMeasure) = ∫ w, speed k w * g w := by
  rw [collisionMeasure] at hi ⊢
  rw [integral_prod _ hi]
  simp only [multiplier, integral_mul_const, integral_collisionWeight, speed]

/-- Lifting the integrability of the speed-weighted velocity integral to the
full angular measure. -/
theorem integrable_multiplier (k : Kernel) {g : Vel → ℝ} (hg : Measurable g)
    (hi : Integrable (fun w => speed k w * g w)) :
    Integrable (fun p => multiplier k p * g p.1) collisionMeasure := by
  have hm : Measurable (fun p : CollisionSpace => multiplier k p * g p.1) :=
    (measurable_multiplier k).mul (hg.comp measurable_fst)
  rw [collisionMeasure]
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun w => (collisionWeight_integrable k w).mul_const (g w)
  · have hs (w : Vel) : (∫ σ, ‖multiplier k (w,σ) * g w‖ ∂scattering) =
        ‖speed k w * g w‖ := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multiplier_nonneg k _),
        abs_of_nonneg (speed_nonneg k _)]
      simp only [multiplier, integral_mul_const, integral_collisionWeight, speed]
    simp only [hs]
    exact hi.norm

/-- The singular part of the radial factor on the open unit ball. -/
def nearSpeed (k : Kernel) : Vel → ℝ := (ball 0 1).indicator (speed k)

/-- The soft singularity is locally integrable precisely in the range needed here. -/
theorem nearSpeed_integrable (k : Kernel) : Integrable (nearSpeed k) := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  unfold nearSpeed
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -k.γ)
    (by rw [hd]; norm_num) (by rw [hd]; push_cast; linarith [k.gt_neg_three]) ?_
    (speed_measurable k).aestronglyMeasurable
  exact Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (speed_nonneg ..), neg_neg, one_mul]
    exact le_rfl

/-- Separating the local singular part and the decaying part of a positive
bounded input gives an absolute-integral estimate independent of translation. -/
theorem multiplier_bound (k : Kernel) {g : Vel → ℝ} (hm : Measurable g)
    (hg : Integrable g) (hb : ∀ w, 0 ≤ g w ∧ g w ≤ 1) :
    Integrable (fun p => multiplier k p * g p.1) collisionMeasure ∧
    (∫ p, multiplier k p * g p.1 ∂collisionMeasure) ≤ (∫ w, nearSpeed k w) + ∫ w, g w := by
  have h (w : Vel) : speed k w * g w ≤ nearSpeed k w + g w := by
    by_cases hw : w ∈ ball (0 : Vel) 1
    · rw [nearSpeed, indicator_of_mem hw]
      exact (mul_le_of_le_one_right (speed_nonneg ..) (hb w).2).trans
        (le_add_of_nonneg_right (hb w).1)
    · rw [nearSpeed, indicator_of_notMem hw, zero_add]
      have hs : 1 ≤ ‖w‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hw)
      exact mul_le_of_le_one_left (hb w).1 (Real.rpow_le_one_of_one_le_of_nonpos hs k.nonpos)
  have hi := (nearSpeed_integrable k).add hg
  have his : Integrable (fun w => speed k w * g w) := by
    refine hi.mono' ((speed_measurable k).mul hm).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (speed_nonneg ..) (hb w).1)]
      exact h w
  have hmul := integrable_multiplier k hm his
  refine ⟨hmul, ?_⟩
  rw [integral_multiplier k g hmul, ← integral_add (nearSpeed_integrable k) hg]
  exact integral_mono his hi h

/-- A Gaussian remainder after factoring out the order weight. -/
def partnerGaussian (t : ℝ) (z : Phase) (p : CollisionSpace) : ℝ :=
  Real.exp (-(partner t z p ^ 2) / 8)

/-- Uniform integral estimate, allowing all nonnegative measurable cutoffs
with the normalisation of (1.1). -/
theorem partner_integral_uniform (k₀ : Kernel) {T : ℝ} (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → ∀ t : ℝ, t ≤ T → ∀ z,
      Integrable (fun p => multiplier k p * partnerGaussian t z p) collisionMeasure ∧
      (∫ p, multiplier k p * partnerGaussian t z p ∂collisionMeasure) ≤ C := by
  let g := fun w : Vel => Real.exp (-‖w‖ ^ 2 / 8)
  have hg : Integrable g := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := ((1 / 8 : ℝ) : ℂ)) (by norm_num) 0 (0 : Vel)
    refine h.norm.congr (Eventually.of_forall fun w => ?_)
    simp only [g, Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    ring
  have hI : 0 ≤ ∫ w, g w := integral_nonneg fun _ => (Real.exp_pos _).le
  have h₀ := sub_pos.mpr hT
  have hs : 0 ≤ ∫ w, nearSpeed k₀ w :=
    integral_nonneg fun w => indicator_nonneg (fun x _ => speed_nonneg k₀ x) w
  refine ⟨(∫ w, nearSpeed k₀ w) + ((1 - T) ^ 3)⁻¹ * ∫ w, g w, by positivity,
    fun k hk t ht z => ?_⟩
  have hnear : nearSpeed k₀ = nearSpeed k := by
    unfold nearSpeed speed
    rw [hk]
  rw [hnear]
  have hc := sub_pos.mpr (ht.trans_lt hT)
  let f := fun b : Vel => g (Y z + b)
  have hf : Integrable f := hg.comp_add_left (Y z)
  have ha := (integrable_comp_smul_iff volume f hc.ne').mpr hf
  have hm : Measurable fun b : Vel => f ((1-t) • b) := by unfold f g; fun_prop
  have hb (b : Vel) : 0 ≤ f ((1-t) • b) ∧ f ((1-t) • b) ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩
  obtain ⟨hi,h⟩ := multiplier_bound k hm ha hb
  refine ⟨hi,h.trans (add_le_add_right ?_ _)⟩
  rw [Measure.integral_comp_smul volume f, show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]
  have he : (∫ b, f b) = ∫ b, g b := integral_add_left_eq_self g (Y z)
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ h₀.le (by linarith only [ht]) 3)) hI

/-- Uniform partner integral on a pre-focus slab for a fixed kernel. -/
theorem partner_integral (k : Kernel) {T : ℝ} (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ T → ∀ z,
      Integrable (fun p => multiplier k p * partnerGaussian t z p) collisionMeasure ∧
      (∫ p, multiplier k p * partnerGaussian t z p ∂collisionMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := partner_integral_uniform k hT
  exact ⟨C,hC,h k rfl⟩

end BoltzmannSoft.Regular
