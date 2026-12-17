module

public import BoltzmannSoft.Regularity.Partner

/-!
# Collision terms in relative coordinates

For §2.4, `eq:be` (1.1), write the incoming partner as v+b.
Every occurrence of the unknown becomes a translation in phase.
In `outgoing_eq` the full angular kernel is unchanged by these translations.
In `incoming_eq` angular normalisation gives exactly the collision frequency.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Regular

/-- Product at the two incoming or outgoing points in characteristic coordinates. -/
def pair (S : Split) (F G : Field) (t : ℝ) (z : Phase) (p : CollisionSpace) : ℝ :=
  F t (shift t z (S.left p)) * G t (shift t z (S.right p))

/-- A collision integral allowing polynomially growing multipliers. -/
def bilinear (S : Split) (a : CollisionSpace → ℝ) (F G : Field) (t : ℝ) (z : Phase) : ℝ :=
  ∫ p, a p * pair S F G t z p ∂collisionMeasure

/-- The full collision operator, evaluated along a free line. -/
def collision (k : Kernel) (F : Field) : Field :=
  bilinear outgoing (multiplier k) F F - bilinear incoming (multiplier k) F F

/-- Evaluating a shifted trajectory restores the same spatial argument. -/
theorem moving_shift (f : Gas) (t : ℝ) (z : Phase) (b : Vel) :
    moving f t (shift t z b) = f t (z.1 + t • z.2) (z.2 + b) := by
  simp only [moving, shift, Prod.fst_add, Prod.snd_add]
  rw [show z.1 + (-t) • b + t • (z.2 + b) = z.1 + t • z.2 by module]

private theorem translated_V (v b σ : Vel) :
    v + postV 0 b σ = postV v (v + b) σ := by
  unfold postV
  rw [sub_add_eq_sub_sub, sub_self]
  module

private theorem translated_W (v b σ : Vel) :
    v + postW 0 b σ = postW v (v + b) σ := by
  unfold postW
  rw [sub_add_eq_sub_sub, sub_self]
  module

private theorem pair_gain (k : Kernel) (f g : Gas) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    multiplier k p * pair outgoing (moving f) (moving g) t z p =
      gainTerm k (f t (z.1 + t • z.2)) (g t (z.1 + t • z.2)) z.2 (z.2 + p.1, p.2) := by
  simp only [pair, outgoing, moving_shift, translated_V, translated_W, multiplier, gainTerm,
    sub_add_eq_sub_sub, sub_self, zero_sub, collisionWeight_neg]

/-- Absolute convergence in relative coordinates implies absolute
convergence of the gain integral in physical coordinates. -/
theorem outgoing_integrable (k : Kernel) (f g : Gas) (t : ℝ) (z : Phase)
    (hi : Integrable (fun p => multiplier k p * pair outgoing (moving f) (moving g) t z p)
      collisionMeasure) :
    Integrable (gainTerm k (f t (z.1 + t • z.2)) (g t (z.1 + t • z.2)) z.2)
      collisionMeasure := by
  have hp := (measurePreserving_add_left volume z.2).prod (MeasurePreserving.id scattering)
  have he : MeasurableEmbedding (Prod.map (fun b => z.2 + b) (id : Dir → _)) :=
    (MeasurableEquiv.addLeft z.2).measurableEmbedding.prodMap MeasurableEmbedding.id
  simp only [pair_gain] at hi
  exact (hp.integrable_comp_emb he).mp hi

/-- Absolute convergence of an incoming integral with nonzero first
factor implies absolute convergence of the collision frequency. -/
theorem incoming_integrable (k : Kernel) (f g : Gas) (t : ℝ) (z : Phase)
    (hf : moving f t z ≠ 0)
    (hi : Integrable (fun p => multiplier k p * pair incoming (moving f) (moving g) t z p)
      collisionMeasure) :
    Integrable (fun w => ‖z.2 - w‖ ^ k.γ * g t (z.1 + t • z.2) w) := by
  rw [collisionMeasure] at hi
  have hp := measurePreserving_add_left volume z.2
  refine (hp.integrable_comp_emb (MeasurableEquiv.addLeft z.2).measurableEmbedding).mp ?_
  refine (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hf) _).mp ?_
  refine hi.integral_prod_left.congr (Eventually.of_forall fun b => ?_)
  simp only [pair, incoming, moving_shift, add_zero, multiplier, integral_mul_const,
    integral_collisionWeight, Function.comp_apply, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  unfold moving
  ring

/-- In relative coordinates the outgoing term is exactly the gain. -/
theorem outgoing_eq (k : Kernel) (f g : Gas) (t : ℝ) (z : Phase) :
    bilinear outgoing (multiplier k) (moving f) (moving g) t z =
      gain k f g t (z.1 + t • z.2) z.2 := by
  have hp := (measurePreserving_add_left volume z.2).prod (MeasurePreserving.id scattering)
  have he : MeasurableEmbedding (Prod.map (fun b => z.2 + b) (id : Dir → _)) :=
    (MeasurableEquiv.addLeft z.2).measurableEmbedding.prodMap MeasurableEmbedding.id
  simp only [bilinear, pair_gain]
  exact hp.integral_comp he _

/-- In relative coordinates the incoming term is exactly the loss. -/
theorem incoming_eq (k : Kernel) (f g : Gas) (t : ℝ) (z : Phase)
    (hi : Integrable (fun p => multiplier k p * pair incoming (moving f) (moving g) t z p)
      collisionMeasure) :
    bilinear incoming (multiplier k) (moving f) (moving g) t z =
      moving f t z * loss k g t (z.1 + t • z.2) z.2 := by
  let H := fun w : Vel => ‖z.2 - w‖ ^ k.γ * g t (z.1 + t • z.2) w
  let F := fun b : Vel => moving f t z * g t (z.1 + t • z.2) (z.2 + b)
  have hp (p : CollisionSpace) : pair incoming (moving f) (moving g) t z p = F p.1 := by
    simp only [pair, incoming, moving_shift, add_zero]
    rfl
  simp only [bilinear, hp] at hi ⊢
  rw [integral_multiplier k F hi]
  have h (b : Vel) : speed k b * F b = moving f t z * H (z.2 + b) := by
    simp only [H, F, speed, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    ring
  simp only [h, integral_const_mul]
  rw [integral_add_left_eq_self]
  rfl

end BoltzmannSoft.Regular
