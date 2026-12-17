module

public import BoltzmannSoft.Regularity.TameCollision

/-!
# The integrated equation on a pre-focus slab

For the smoothness assertion of Theorem 1 (`theo:main`, §2.4), it
suffices to know `eq:be` (1.1) integrated along all lines, joint
continuity, and the upper Gaussian envelope in `eq:approx` (2.5). These are the
fields of `PreFocus`. No integrability or differentiability of a derivative
is assumed. The equation in characteristic variables, `moving_equation`,
uses an integral with a fixed kernel under translations of phase space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Regular

/-- The pre-focus hypotheses used in the regularity argument. -/
structure PreFocus (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Continuity of the density, up to the initial boundary. -/
  continuous : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ)
  /-- Pointwise control by the transported envelope. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico (0:ℝ) 1, ∀ x v, |f t x v| ≤ C * envelope k t x v
  /-- Initial-value equation along every free line. -/
  equation : ∀ t ∈ Ico (0:ℝ) 1, ∀ y v, f t (y + t • v) v = datum k d y v +
    ∫ u in Icc 0 t, gain k f f u (y + u • v) v -
      f u (y + u • v) v * loss k f u (y + u • v) v

variable {k : Kernel} {d T t : ℝ} {f : Gas}

/-- The initial trace in the integrated equation is the prescribed datum. -/
theorem PreFocus.initial (hf : PreFocus k d f) (x v : Vel) : f 0 x v = datum k d x v := by
  simpa using hf.equation 0 ⟨le_rfl,zero_lt_one⟩ x v

/-- Joint continuity in characteristic coordinates. -/
theorem PreFocus.moving_cont (hf : PreFocus k d f) (hT : T < 1) :
    ContinuousOn (fun p : ℝ × Phase => moving f p.1 p.2) (Icc 0 T ×ˢ univ) := by
  refine hf.continuous.comp
    (f := fun p : ℝ × Phase => (p.1,p.2.1 + p.1 • p.2.2,p.2.2)) (by fun_prop) ?_
  exact fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hT⟩,mem_univ _⟩

/-- The order-zero bound is transported along free lines. -/
theorem moving_Z (hf : PreFocus k d f) {c : ℝ} (hc : c ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ z, |moving f t z| ≤ C * Z k 0 c z := by
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨C,hC,fun t ht z => (h t ht (z.1 + t • z.2) z.2).trans ?_⟩
  have he : focusY t (z.1 + t • z.2) z.2 = Y z := by unfold focusY Y; module
  rw [envelope, he, Z, orderWeight, pow_zero, mul_one]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (profile_pos ..).le) hC
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y z‖)]

/-- The exact order weight has polynomial Gaussian growth. -/
theorem Z_polynomial (k : Kernel) (j : ℕ) (z : Phase) :
    Z k j (1/2) z ≤ radialWidth k 1 ^ j * radius z ^ (3 * j) * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
  have hz := radius_one z
  have hr := radius_pos z
  have hp := radial_pos k (paperRadius_pos z)
  have h₀ := radial_pos k zero_lt_one
  have h : radialWidth k (paperRadius z) ≤ radius z ^ 3 * radialWidth k 1 :=
    radial_scale k hz (paperRadius_pos z) zero_lt_one (by rw [mul_one]; exact (paperRadius_le z).1)
  have h₁ : orderWeight k j z ≤ radialWidth k 1 ^ j * radius z ^ (3*j) := by
    refine (mul_le_of_le_one_left (pow_nonneg hp.le j) (profile_le_one k z.2)).trans ?_
    exact (pow_le_pow_left₀ hp.le h j).trans_eq (by rw [mul_pow,pow_mul,mul_comm])
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (by linarith only [sq_nonneg ‖Y z‖]))
    (Real.exp_pos _).le (by positivity)

/-- A field with the exact characteristic weight falls in the class
used to justify all differentiations of the collision integrals. -/
theorem tame_of_Z {F : Field} {C : ℝ} {j : ℕ}
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (hC : 0 ≤ C) (h : ∀ t ∈ Icc 0 T, ∀ z, |F t z| ≤ C * Z k j (1/2) z) :
    Tame T F := by
  have hp := radial_pos k zero_lt_one
  refine ⟨hc, C * radialWidth k 1 ^ j, by positivity, 3*j,fun t ht z => ?_⟩
  exact (h t ht z).trans ((mul_le_mul_of_nonneg_left (Z_polynomial k j z) hC).trans_eq
    (by ring))

/-- The original solution is tame on every closed slab. -/
theorem PreFocus.moving_tame (hf : PreFocus k d f) (hT : T < 1) : Tame T (moving f) := by
  obtain ⟨C,hC,h⟩ := moving_Z hf (by norm_num : (1:ℝ)/2 ≤ 1)
  exact tame_of_Z (hf.moving_cont hT) hC fun t ht => h t ⟨ht.1,ht.2.trans_lt hT⟩

/-- Absolute convergence in relative collision variables. -/
theorem integrable_pair (hf : PreFocus k d f) (ht : t ∈ Ico (0:ℝ) 1) (z : Phase) (S : Split) :
    Integrable (fun p => multiplier k p * pair S (moving f) (moving f) t z p)
      collisionMeasure :=
  (hf.moving_tame ht.2).integrable (hf.moving_tame ht.2) ht.2 S (poly_multiplier k)
    ⟨ht.1,le_rfl⟩ z

/-- The collision operator is time integrable along each free line. -/
theorem collision_integrable (hf : PreFocus k d f) (ht : t < 1) (z : Phase) :
    IntegrableOn (fun u => collision k (moving f) u z) (Icc 0 t) := by
  have h := hf.moving_tame ht
  have hc (S : Split) :
      ContinuousOn (fun u => bilinear S (multiplier k) (moving f) (moving f) u z) (Icc 0 t) :=
    (h.bilinear h ht S (poly_multiplier k)).cont.comp
      (f := fun u => (u,z)) (by fun_prop) (fun _ hu => ⟨hu,mem_univ _⟩)
  exact ((hc outgoing).sub (hc incoming)).integrableOn_Icc

/-- Equation (1.1) holds in characteristic coordinates at every point
of the pre-focus slab. -/
theorem moving_equation (hf : PreFocus k d f) (ht : t ∈ Ico (0 : ℝ) 1) (z : Phase) :
    moving f t z = datum k d z.1 z.2 + ∫ u in Icc 0 t, collision k (moving f) u z := by
  refine (hf.equation t ht z.1 z.2).trans (congrArg (datum k d z.1 z.2 + ·) ?_)
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  simp only [collision,Pi.sub_apply,outgoing_eq,
    incoming_eq k f f u z (integrable_pair hf ⟨hu.1,hu.2.trans_lt ht.2⟩ z incoming),moving]

end BoltzmannSoft.Regular
