module

public import BoltzmannBlowup.Fluid.Regular.Basic
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Bounded fluctuations and the Maxwell collision operator

For local existence in `sec:regular`, conjugate the full density by the
square root Maxwellian. The remaining weight on the partner velocity
is integrable, yielding a locally Lipschitz operation in the uniform norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.Regular

/-- Partner mass of the square root Maxwellian. -/
def partnerMass : ℝ := ∫ p : CollisionSpace, sqrtM p.1 ∂collisionMeasure

/-- Positivity of the partner integral. -/
theorem partnerMass_nonneg : 0 ≤ partnerMass :=
  integral_nonneg (fun p => (sqrtM_pos p.1).le)

/-- The partner Maxwellian is integrable against the collision measure. -/
theorem partner_integrable :
    Integrable (fun p : CollisionSpace => sqrtM p.1) collisionMeasure :=
  integrable_sqrtM.comp_fst scattering

/-- A uniform velocity bound on the square root Maxwellian. -/
theorem sqrtM_bound : ∃ B : ℝ, 0 < B ∧ ∀ v, |sqrtM v| ≤ B := by
  refine ⟨sqrtM 0, sqrtM_pos _, fun v => ?_⟩
  rw [abs_of_pos (sqrtM_pos _), sqrtM_eq, sqrtM_eq, norm_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

/-- Conservation of the product of the square root Maxwellians. -/
theorem sqrtM_pair (v : Vel) (p : CollisionSpace) :
    sqrtM (postV v p.1 p.2) * sqrtM (postW v p.1 p.2) = sqrtM v * sqrtM p.1 := by
  have hσ : ‖p.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
  simp only [sqrtM_eq]
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ _ _ (Real.exp (-(‖p.1‖ ^ 2) / 4)),
    ← Real.exp_add,← Real.exp_add]
  congr 2
  linarith only [collision_energy v p.1 _ hσ]

variable {f g : Vel → ℝ} {A B D : ℝ}

/-- Simplification of the symmetric integrand for equal inputs. -/
theorem gammaTerm_self (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    gammaTerm f f v p = sqrtM p.1 * (QplusTerm f f v p - f v * f p.1) := by
  unfold gammaTerm
  ring

/-- Pointwise bound on the integrand for two bounded velocity slices. -/
theorem gammaTerm_abs_le (hf : ∀ v, |f v| ≤ A) (hg : ∀ v, |g v| ≤ B)
    (v : Vel) (p : CollisionSpace) :
    |gammaTerm f g v p| ≤ (2*A*B) * sqrtM p.1 := by
  have h (u w : Vel) : |f u * g w| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf u))
  have h' (u w : Vel) : |g u * f w| ≤ A * B := by
    rw [mul_comm]
    exact h _ _
  have hh {a b : ℝ} (ha : |a| ≤ A*B) (hb : |b| ≤ A*B) : |(a+b)/2| ≤ A*B := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le a b,ha,hb]
  unfold gammaTerm QplusTerm
  rw [abs_mul,abs_of_pos (sqrtM_pos _),mul_comm _ (sqrtM _)]
  apply mul_le_mul_of_nonneg_left _ (sqrtM_pos _).le
  exact (abs_sub _ _).trans ((add_le_add (hh (h _ _) (h' _ _))
    (hh (h _ _) (h' _ _))).trans_eq (by ring))

/-- Absolute convergence of the fluctuation collision integral for
continuous, bounded inputs. -/
theorem integrable_gammaTerm (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ v, |f v| ≤ A) (hg : ∀ v, |g v| ≤ B) (v : Vel) :
    Integrable (gammaTerm f g v) collisionMeasure := by
  have hc : Continuous (gammaTerm f g v) := by
    have := continuous_sqrtM
    unfold gammaTerm QplusTerm postV postW
    fun_prop
  refine (partner_integrable.const_mul (2*A*B)).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact gammaTerm_abs_le hf hg v p

/-- Local bound on the conjugated collision integral. -/
theorem gamma_bound (hf : ∀ v, |f v| ≤ A) (hg : ∀ v, |g v| ≤ B) (v : Vel) :
    |Γ f g v| ≤ 2*A*B*partnerMass := by
  rw [Γ,← Real.norm_eq_abs,partnerMass,← integral_const_mul]
  exact norm_integral_le_of_norm_le (partner_integrable.const_mul _) (Eventually.of_forall
    fun p => by rw [Real.norm_eq_abs]; exact gammaTerm_abs_le hf hg v p)

/-- The conjugated collision map is locally Lipschitz in the supremum norm. -/
theorem gamma_self_change (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ v, |f v| ≤ B) (hg : ∀ v, |g v| ≤ B) (h : ∀ v, |f v - g v| ≤ D) (v : Vel) :
    |Γ f f v - Γ g g v| ≤ 4 * B * partnerMass * D := by
  have hB := (abs_nonneg _).trans (hf v)
  have hD := (abs_nonneg _).trans (h v)
  have hp (u w : Vel) : |f u * f w - g u * g w| ≤ 2 * B * D := by
    rw [show f u * f w - g u * g w = (f u - g u) * f w + g u * (f w - g w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (h _) (hf _) (abs_nonneg _) hD)
      (mul_le_mul (hg _) (h _) (abs_nonneg _) hB)).trans_eq (by ring)
  rw [Γ,Γ,← integral_sub (integrable_gammaTerm hfc hfc hf hf v)
    (integrable_gammaTerm hgc hgc hg hg v), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (partner_integrable.const_mul (4*B*D)) ?_).trans_eq ?_
  · refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,gammaTerm_self,gammaTerm_self,← mul_sub,sub_sub_sub_comm,
      abs_mul,abs_of_pos (sqrtM_pos _),mul_comm _ (sqrtM _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (hp _ _) (hp _ _)).trans_eq (by ring))) (sqrtM_pos _).le
  · rw [integral_const_mul, partnerMass]
    ring

/-- The gain can be dropped in a lower bound for nonnegative inputs. -/
theorem gamma_self_lower (hfc : Continuous f) (hf : ∀ v, f v ∈ Icc 0 B) (v : Vel) :
    -(B * partnerMass) * f v ≤ Γ f f v := by
  have h : ∀ u, |f u| ≤ B := fun u => (abs_of_nonneg (hf u).1).trans_le (hf u).2
  rw [show -(B * partnerMass) * f v = (-(B * f v)) * partnerMass by ring,
    partnerMass,← integral_const_mul]
  refine integral_mono (partner_integrable.const_mul _)
    (integrable_gammaTerm hfc hfc h h v) (fun p => ?_)
  rw [gammaTerm_self,mul_comm _ (sqrtM _)]
  have hq : 0 ≤ QplusTerm f f v p := mul_nonneg (hf _).1 (hf _).1
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hq,mul_le_mul_of_nonneg_left (hf p.1).2 (hf v).1]) (sqrtM_pos _).le

/-- Joint continuity of the collision operator, allowing arbitrary
continuous auxiliary parameters and a moving test velocity. -/
theorem continuousOn_gamma_self {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {S : Set α} {F : α → Vel → ℝ} {V : α → Vel}
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ univ)) (hv : ContinuousOn V S)
    (hb : ∀ x ∈ S, ∀ v, |F x v| ≤ B) :
    ContinuousOn (fun x => Γ (F x) (F x) (V x)) S := by
  refine continuousOn_of_dominated (F := fun x => gammaTerm (F x) (F x) (V x))
    ?_ ?_ (partner_integrable.const_mul (2*B*B)) ?_
  · intro x hx
    have h : Continuous (F x) :=
      hc.comp_continuous (f := fun v => (x,v)) (by fun_prop) (fun _ => ⟨hx,mem_univ _⟩)
    exact (integrable_gammaTerm h h (hb x hx) (hb x hx) _).aestronglyMeasurable
  · intro x hx
    exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact gammaTerm_abs_le (hb x hx) (hb x hx) _ _
  · refine Eventually.of_forall fun p => ?_
    have h (U : α → Vel) (hu : ContinuousOn U S) :
        ContinuousOn (fun x => F x (U x)) S :=
      hc.comp (f := fun x => (x,U x)) (continuousOn_id.prodMk hu)
        (fun _ hx => ⟨hx,mem_univ _⟩)
    simp only [gammaTerm_self,QplusTerm]
    refine continuousOn_const.mul (((h _ ?_).mul (h _ ?_)).sub ((h V hv).mul
      (h _ continuousOn_const)))
    · unfold postV
      fun_prop
    · unfold postW
      fun_prop

end BoltzmannBlowup.Fluid.Regular
