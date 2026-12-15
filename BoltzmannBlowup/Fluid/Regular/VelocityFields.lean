module

public import BoltzmannBlowup.Fluid.Regular.Relative

/-!
# Fields with uniform velocity decay

For joint time and phase smoothness in `sec:regular` it is convenient to
work in physical coordinates. Collision integrals use the relative
velocity as variable. The energy identity controls the weights of both
the observation velocity and the relative velocity, uniformly over the
whole slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannBlowup.Regular (Split outgoing incoming)

namespace BoltzmannBlowup.Fluid.Regular

/-- A jointly continuous scalar field with rapid velocity decay uniformly
in space and time. Here the phase variables are physical coordinates. -/
structure VelocityField (S : ℝ) (U : Material) : Prop where
  /-- Continuity through the ends of the interval. -/
  cont : ContinuousOn (Function.uncurry U) (Icc 0 S ×ˢ univ)
  /-- Uniform decay for every polynomial velocity weight. -/
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ z : Phase,
    (1+‖z.2‖)^k * |U t z| ≤ C

/-- Physical collision integrand with a pair of relative displacements. -/
def pairTerm (P : Split) (U V : Material) (t : ℝ) (z : Phase) (p : CollisionSpace) :=
  U t (z + (0,P.left p)) * V t (z + (0,P.right p))

/-- Average of the physical collision integrand. -/
def average (P : Split) (U V : Material) : Material := fun t z =>
  ∫ p, pairTerm P U V t z p ∂collisionMeasure

variable {S : ℝ} {U V : Material}

/-- The zero field has rapid velocity decay. -/
theorem VelocityField.zero (S : ℝ) : VelocityField S (fun _ _ => 0) :=
  ⟨continuousOn_const,fun _ => ⟨0,le_rfl,by simp⟩⟩

/-- Sums preserve uniform velocity decay. -/
theorem VelocityField.add (hu : VelocityField S U) (hv : VelocityField S V) :
    VelocityField S (fun t z => U t z + V t z) := by
  refine ⟨hu.cont.add hv.cont,fun k => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.bound k
  obtain ⟨B,hB,hb⟩ := hv.bound k
  refine ⟨A+B,by positivity,fun t ht z => ?_⟩
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (ha t ht z) (hb t ht z)

/-- A constant multiple preserves uniform velocity decay. -/
theorem VelocityField.scale (hu : VelocityField S U) (b : ℝ) :
    VelocityField S (fun t z => b * U t z) := by
  refine ⟨continuousOn_const.mul hu.cont,fun k => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.bound k
  refine ⟨|b| * A,by positivity,fun t ht z => ?_⟩
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ha _ ht _) (abs_nonneg _)

/-- Multiplying by a linear velocity component costs one power. -/
theorem VelocityField.component (hu : VelocityField S U) (c : Vel →L[ℝ] ℝ) :
    VelocityField S (fun t z => c z.2 * U t z) := by
  refine ⟨(c.continuous.comp continuous_snd.snd).continuousOn.mul hu.cont,fun k => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.bound (k+1)
  refine ⟨‖c‖ * A,by positivity,fun t ht z => ?_⟩
  have hc : |c z.2| ≤ ‖c‖ * (1+‖z.2‖) := by
    rw [← Real.norm_eq_abs]
    exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (abs_nonneg _)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha t ht z) (norm_nonneg c))
  rw [pow_succ]
  exact le_of_eq (by ring)

private theorem pair_radii (P : Split) (v : Vel) (p : CollisionSpace) :
    1+‖v‖ ≤ (1+‖v + P.left p‖) * (1+‖v + P.right p‖) ∧
    1+‖p.1‖ ≤ 2 * ((1+‖v + P.left p‖) * (1+‖v + P.right p‖)) := by
  have he := P.energy v 1 p
  simp only [one_smul] at he
  have h (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (heq : a^2 + b^2 = x^2 + y^2) : x ≤ a+b := by
    nlinarith only [ha,hb,heq,mul_nonneg ha hb,sq_nonneg y]
  have h₁ := h _ _ _ _ (norm_nonneg _) (norm_nonneg _) he
  rw [add_comm (‖v‖ ^ 2)] at he
  have h₂ := h _ _ _ _ (norm_nonneg _) (norm_nonneg _) he
  have ht := norm_sub_le (v+p.1) v
  rw [add_sub_cancel_left] at ht
  constructor <;> nlinarith only [h₁,h₂,ht,
    mul_nonneg (norm_nonneg (v+P.left p)) (norm_nonneg (v+P.right p))]

private theorem pair_weights (P : Split) (v : Vel) (p : CollisionSpace) (k : ℕ) :
    (1+‖v‖)^k * (1+‖p.1‖)^4 ≤ 2^4 *
      ((1+‖v + P.left p‖)^(k+4) * (1+‖v + P.right p‖)^(k+4)) := by
  obtain ⟨ha,hb⟩ := pair_radii P v p
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ha k)
    (pow_le_pow_left₀ (by positivity) hb 4) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow 2,mul_left_comm,← pow_add,mul_pow]

private theorem weight_product {a b c d e f A B : ℝ} (hb : 0 < b)
    (hd : 0 ≤ d) (hA : 0 ≤ A) (hw : a*b ≤ 2^4 * (c*d))
    (he : c * |e| ≤ A) (hf : d * |f| ≤ B) :
    a * |e*f| ≤ 2^4 * (A*B) * b⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ hb,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [abs_mul,mul_assoc,mul_mul_mul_comm c]
  exact mul_le_mul_of_nonneg_left (mul_le_mul he hf (by positivity) hA) (by positivity)

/-- The translated physical integrand has a common integrable majorant
after any fixed weight at the output. -/
theorem VelocityField.majorant (hu : VelocityField S U) (hv : VelocityField S V)
    (P : Split) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ z p,
      (1+‖z.2‖)^k * |pairTerm P U V t z p| ≤ C * tail p.1 := by
  obtain ⟨A,hA,ha⟩ := hu.bound (k+4)
  obtain ⟨B,hB,hb⟩ := hv.bound (k+4)
  refine ⟨2^4 * (A*B),by positivity,fun t ht z p => ?_⟩
  have h₁ := ha t ht (z+(0,P.left p))
  have h₂ := hb t ht (z+(0,P.right p))
  simp only [Prod.snd_add] at h₁ h₂
  exact weight_product (by positivity) (by positivity) hA (pair_weights P z.2 p k) h₁ h₂

/-- Domination on the entire time slab by a single integrable function. -/
theorem VelocityField.dominated (hu : VelocityField S U) (hv : VelocityField S V)
    (P : Split) :
    ∃ W : CollisionSpace → ℝ, Integrable W collisionMeasure ∧
      ∀ t ∈ Icc 0 S, ∀ z p, |pairTerm P U V t z p| ≤ W p := by
  obtain ⟨A,_,ha⟩ := hu.majorant hv P 0
  exact ⟨_,(integrable_tail.comp_fst scattering).const_mul A,
    fun t ht z p => by simpa only [pow_zero,one_mul] using ha t ht z p⟩

/-- Absolute convergence of each physical pair integral. -/
theorem VelocityField.integrable (hu : VelocityField S U) (hv : VelocityField S V)
    (P : Split) {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    Integrable (pairTerm P U V t z) collisionMeasure := by
  obtain ⟨_,hi,hb⟩ := hu.dominated hv P
  have hc : Continuous (pairTerm P U V t z) := by
    have hl := P.left_cont
    have hr := P.right_cont
    exact ((continuous_slice hu.cont ht).comp
      (f := fun p => z + (0,P.left p)) (by fun_prop)).mul
        ((continuous_slice hv.cont ht).comp (f := fun p => z + (0,P.right p)) (by fun_prop))
  exact hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact hb _ ht _ _)

/-- Physical collisions preserve continuity and rapid velocity decay. -/
theorem VelocityField.average (hu : VelocityField S U) (hv : VelocityField S V)
    (P : Split) : VelocityField S (average P U V) := by
  constructor
  · obtain ⟨_,hi,hb⟩ := hu.dominated hv P
    refine continuousOn_of_dominated
      (F := fun p : ℝ × Phase => pairTerm P U V p.1 p.2)
      (fun p hp => (hu.integrable hv P hp.1 p.2).aestronglyMeasurable) ?_ hi ?_
    · intro p hp
      exact Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact hb _ hp.1 _ q
    · refine Eventually.of_forall fun p => ?_
      have hc {F : Material} (hf : VelocityField S F) (v : Vel) :
          ContinuousOn (fun q : ℝ × Phase => F q.1 (q.2+(0,v))) (Icc 0 S ×ˢ univ) :=
        hf.cont.comp (f := fun q : ℝ × Phase => (q.1,q.2+(0,v))) (by fun_prop)
          (fun _ hq => ⟨hq.1,mem_univ _⟩)
      exact (hc hu (P.left p)).mul (hc hv (P.right p))
  intro k
  obtain ⟨A,hA,ha⟩ := hu.majorant hv P k
  let W := fun p : CollisionSpace => A * tail p.1
  have hi : Integrable W collisionMeasure := (integrable_tail.comp_fst scattering).const_mul A
  refine ⟨∫ p, W p ∂collisionMeasure,integral_nonneg (fun p => mul_nonneg hA
    (tail_pos p.1).le),fun t ht z => ?_⟩
  rw [BoltzmannBlowup.Fluid.Regular.average,← abs_of_nonneg
    (show 0 ≤ (1+‖z.2‖)^k by positivity),← abs_mul,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  exact ha t ht z p

end BoltzmannBlowup.Fluid.Regular
