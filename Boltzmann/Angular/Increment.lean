module

public import Boltzmann.Angular.Taylor
public import Boltzmann.Angular.Cancellation
public import Boltzmann.Collision.Operator

/-!
# Bounds on the angular increment

The proof of `eq:slow` (2.2) requires cancellation for small jumps and a uniform
estimate for the remaining jumps. `Angular.norm_increment_le` applies to
functions and their derivatives. `Angular.norm_integral_increment_le`
then integrates this pointwise estimate without separating the gain and loss.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular

open MeasureTheory Set Filter

/-- The factor c⁻³⁻ᵞ in the integrand of J. -/
def jacobian (γ ρ : ℝ) : ℝ := Real.sqrt (1 + ρ ^ 2) ^ (3 + γ)

/-- Explicit bounds on the Jacobian and its difference from one. -/
theorem jacobian_bounds {γ ρ : ℝ} (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    1 ≤ jacobian γ ρ ∧ jacobian γ ρ ≤ 4 ∧ jacobian γ ρ - 1 ≤ 3 * ρ ^ 2 := by
  have h := (slow_sqrt_lower ρ).1
  refine ⟨Real.one_le_rpow h (by linarith), ?_⟩
  have hu : jacobian γ ρ ≤ (1 + ρ ^ 2) ^ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le h (by linarith : 3 + γ ≤ (4 : ℝ))).trans ?_
    rw [Real.rpow_ofNat, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ρ)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function and its Hessian bounded on a ball in phase space. -/
structure LocalBound (F : Vel × Vel → E) (z : Vel × Vel) (r M : ℝ) : Prop where
  /-- Twice differentiable with continuous derivatives. -/
  smooth : ContDiff ℝ 2 F
  /-- Bound on the values throughout the ball. -/
  value : ∀ y, ‖y - z‖ ≤ r → ‖F y‖ ≤ M
  /-- Bound on the Fréchet Hessian throughout the ball. -/
  second : ∀ y, ‖y - z‖ ≤ r → ‖iteratedFDeriv ℝ 2 F y‖ ≤ M

/-- The azimuthally averaged increment, before integration against μ.
For scalar functions its integral is `slow`. -/
def increment (γ : ℝ) (F : Vel × Vel → E) (z : Vel × Vel) (r : ℝ) (e : Vel) (ρ : ℝ) : E :=
  jacobian γ ρ • average F z (r * ρ) e - F z

/-- Strong measurability of the angular integrand. -/
theorem measurable_increment {F : Vel × Vel → E} (hF : Continuous F) (γ : ℝ)
    (z : Vel × Vel) (r : ℝ) (e : Vel) :
    StronglyMeasurable (increment γ F z r e) := by
  have hj : StronglyMeasurable (jacobian γ) := by
    apply Continuous.stronglyMeasurable
    unfold jacobian
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
  exact (hj.smul (measurable_average hF z r e)).sub stronglyMeasurable_const

/-- Agreement with the definition of J from the collision operator. -/
theorem slow_eq (γ : ℝ) (μ : Measure ℝ) (F : Vel × Vel → ℝ) (z : Vel × Vel) (r : ℝ) (e : Vel) :
    slow γ μ (fun w => F (z.1, w)) z.2 r e =
      ∫ ρ, increment γ F z r e ρ ∂μ := by
  rcases z with ⟨x, v⟩
  simp [increment, slow, jacobian, average, jump_apply, Prod.mk_add_mk]

variable [CompleteSpace E]
variable {F : Vel × Vel → E} {z : Vel × Vel} {γ r M ρ : ℝ}

/-- The average minus its centre is bounded by the smaller of a uniform
and a quadratic bound. -/
theorem norm_average_sub_le (hb : LocalBound F z r M) (hr : 0 ≤ r)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (e : Vel) :
    ‖average F z (r * ρ) e - F z‖ ≤ 2 * M * min 1 ((r * ρ) ^ 2) := by
  have hz := hb.value z (by simpa)
  have hM := (norm_nonneg _).trans hz
  have ha : |r * ρ| ≤ r := by
    rw [abs_of_nonneg (mul_nonneg hr hρ.1.le)]
    exact mul_le_of_le_one_right hr hρ.2
  rcases le_total 1 ((r * ρ) ^ 2) with h | h
  · rw [min_eq_left h, mul_one, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_average_le (fun y hy => hb.value _ (hy.le.trans ha)) e) hz)
  · rw [min_eq_right h]
    refine (average_sub_le hb.smooth hM (fun y hy => hb.second _ (hy.trans ha)) e).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Pointwise bound by the cancellation cost. The estimate is independent
of the dimension of the target. -/
theorem norm_increment_le (hb : LocalBound F z r M) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hr : 0 ≤ r) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (e : Vel) :
    ‖increment γ F z r e ρ‖ ≤ 8 * M * angularCost r ρ := by
  have hz := hb.value z (by simpa)
  have hM := (norm_nonneg _).trans hz
  obtain ⟨h₁, h₂, h₃⟩ := jacobian_bounds hγ hγ' hρ
  have heq : increment γ F z r e ρ =
      jacobian γ ρ • (average F z (r * ρ) e - F z) + (jacobian γ ρ - 1) • F z := by
    rw [increment, smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h₁),
    Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  refine (add_le_add (mul_le_mul h₂ (norm_average_sub_le hb hr hρ e)
    (norm_nonneg _) (by norm_num)) (mul_le_mul h₃ hz (norm_nonneg _) (by positivity))).trans ?_
  unfold angularCost
  linarith only [mul_nonneg hM (sq_nonneg ρ)]


variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- Absolute integrability after the azimuthal cancellation. -/
theorem integrable_increment (hb : LocalBound F z r M) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hr : 0 ≤ r) (e : Vel) : Integrable (increment γ F z r e) L.μ :=
  ((L.integrable_cost r).const_mul (8 * M)).mono'
    (measurable_increment hb.smooth.continuous γ z r e).aestronglyMeasurable
    (L.ae_mem.mono fun _ hρ => norm_increment_le hb hγ hγ' hr hρ e)

/-- Bound on the norm of the angular integral. The same angular constant
works for all the time derivatives and for the phase gradient. -/
theorem norm_integral_increment_le {K : ℝ} (hK : ∀ a : ℝ, 0 ≤ a →
    (∫ ρ, angularCost a ρ ∂L.μ) ≤ K * slowWeight s N a)
    (hb : LocalBound F z r M) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hr : 0 ≤ r) (e : Vel) :
    ‖∫ ρ, increment γ F z r e ρ ∂L.μ‖ ≤ 8 * M * (K * slowWeight s N r) := by
  have hM := (norm_nonneg _).trans (hb.value z (by simpa))
  refine (norm_integral_le_of_norm_le ((L.integrable_cost r).const_mul (8 * M))
    (L.ae_mem.mono fun _ hρ => norm_increment_le hb hγ hγ' hr hρ e)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hK r hr) (by positivity)

end Boltzmann.Angular
