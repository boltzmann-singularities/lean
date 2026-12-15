module

public import BoltzmannBlowup.Regularity.Product
public import BoltzmannBlowup.Regularity.Data
public import BoltzmannBlowup.Conservation.Polar
public import BoltzmannBlowup.Mild.Equation

/-!
# The integrated equation in moving coordinates

For §2.5 and `eq:boltzmann` (1.1), writing the partner velocity as `v+b`
makes every occurrence of the unknown a translation in the phase variables.
The velocity weight and the scattering direction are unchanged by phase
differences. The loss uses the same angular integration as the gain, since
the normalised angular measure has mass one.
The result is `moving_equation`, using `outgoing_eq` and `incoming_eq`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Regular

/-- The common kernel in relative coordinates. -/
def multiplier (k : Kernel) (p : CollisionSpace) : ℝ := speed k p.1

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

private theorem pair_gain (k : Kernel) (f : Gas) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    multiplier k p * pair outgoing (moving f) (moving f) t z p =
      gainTerm k (f t (z.1 + t • z.2)) (f t (z.1 + t • z.2)) z.2 (z.2 + p.1, p.2) := by
  simp only [pair, outgoing, moving_shift, translated_V, translated_W, multiplier, speed, gainTerm,
    sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]

private theorem pair_loss (k : Kernel) (f : Gas) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    multiplier k p * pair incoming (moving f) (moving f) t z p =
      moving f t z * (‖z.2 - (z.2 + p.1)‖ ^ k.γ * f t (z.1 + t • z.2) (z.2 + p.1)) := by
  simp only [pair, incoming, moving_shift, add_zero, multiplier, speed, sub_add_eq_sub_sub,
    sub_self, zero_sub, norm_neg]
  unfold moving
  ring

/-- In relative coordinates the outgoing term is exactly the gain. -/
theorem outgoing_eq (k : Kernel) (f : Gas) (t : ℝ) (z : Phase) :
    bilinear outgoing (multiplier k) (moving f) (moving f) t z =
      gain k f f t (z.1 + t • z.2) z.2 := by
  have hp := (measurePreserving_add_left volume z.2).prod (MeasurePreserving.id scattering)
  have he : MeasurableEmbedding (Prod.map (fun b => z.2 + b) (id : Metric.sphere (0 : Vel) 1 → _)) :=
    (MeasurableEquiv.addLeft z.2).measurableEmbedding.prodMap MeasurableEmbedding.id
  simp only [bilinear, pair_gain]
  exact hp.integral_comp he _

/-- In relative coordinates the incoming term is exactly the full loss. -/
theorem incoming_eq (k : Kernel) (f : Gas) (t : ℝ) (z : Phase) :
    bilinear incoming (multiplier k) (moving f) (moving f) t z =
      moving f t z * loss k f t (z.1 + t • z.2) z.2 := by
  let g := fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t (z.1 + t • z.2) w
  simp only [bilinear, pair_loss, integral_const_mul]
  change moving f t z * (∫ p : CollisionSpace, g (z.2 + p.1) ∂(volume : Measure Vel).prod scattering) =
    moving f t z * ∫ w, g w
  rw [integral_fun_fst (fun w => g (z.2 + w)), integral_add_left_eq_self]
  simp [Measure.real]

variable {k : Kernel} {d T t : ℝ} {f : Gas}

/-- The incoming and outgoing integrals are absolutely convergent before the focus. -/
theorem integrable_pair (hf : IsMildFixedPoint k d f) (ht : t < 1) (z : Phase) (S : Split)
    (hS : S = outgoing ∨ S = incoming) :
    Integrable (fun p => multiplier k p * pair S (moving f) (moving f) t z p)
      collisionMeasure := by
  rcases hS with rfl | rfl
  · simp only [pair_gain]
    exact ((measurePreserving_add_left volume z.2).prod (MeasurePreserving.id scattering)
      ).integrable_comp_of_integrable (hf.1.gain_integrable t (z.1 + t • z.2) z.2)
  · simp only [pair_loss]
    exact (((hf.1.loss_integrable ht.ne (z.1 + t • z.2) z.2).comp_add_left z.2
      ).comp_fst scattering).const_mul (moving f t z)

/-- The transported upper bound is independent of the time coordinate. -/
theorem moving_bound (hf : IsMildFixedPoint k d f) (t : ℝ) (z : Phase) :
    |moving f t z| ≤ 2 * d * (profile k z.2 * Real.exp (-‖Y z‖ ^ 2)) := by
  have h : focusY t (z.1 + t • z.2) z.2 = Y z := by unfold focusY Y; module
  simpa only [envelope, h, moving] using hf.1.abs_le t (z.1 + t • z.2) z.2

/-- The actual solution obeys the zeroth order bound with arbitrary
Gaussian rate below one. -/
theorem moving_Z (hf : IsMildFixedPoint k d f) {c : ℝ} (hc : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z, |moving f t z| ≤ C * Z k 0 c t z := by
  obtain ⟨A, ha, hA⟩ := weight_compare k 0 hc
  have h₀ := hf.1.radius_nonneg
  refine ⟨2 * d * A, mul_nonneg h₀ ha.le, fun t ht z => (moving_bound hf t z).trans ?_⟩
  have h := hA t ht z
  rw [pow_zero, mul_one] at h
  rw [mul_assoc (2 * d) A]
  exact mul_le_mul_of_nonneg_left h h₀

/-- The collision operator is time integrable along each free line. -/
theorem collision_integrable (hf : IsMildFixedPoint k d f) (ht : t ≤ 2) (z : Phase) :
    IntegrableOn (fun u => collision k (moving f) u z) (Icc 0 t) := by
  simp only [collision, Pi.sub_apply, outgoing_eq, incoming_eq, moving]
  exact ((hf.gain_integrable z.1 z.2).sub (hf.loss_integrable z.1 z.2)).mono_set
    (Icc_subset_Icc le_rfl ht)

/-- The integrated signed equation holds in the moving coordinates at every point. -/
theorem moving_equation (hf : IsMildFixedPoint k d f) (ht : t ∈ Icc (0 : ℝ) 2) (z : Phase) :
    moving f t z = datum k d z.1 z.2 + ∫ u in Icc 0 t, collision k (moving f) u z := by
  simp only [collision, Pi.sub_apply, outgoing_eq, incoming_eq, moving]
  exact hf.equation_initial ht z.1 z.2

end BoltzmannBlowup.Regular
