module

public import BoltzmannSoft.Plane.Collision.Operator
public import BoltzmannSoft.Plane.Mild.WeightedIteration

/-!
# Measurability and order on the Borel ball

For the iteration in §2.2 (`eq:map`, (2.4)) we work with pointwise
representatives. The function `attenuation` uses endpoints that vary
with the trajectory. All of the collision and time integrals give
Borel functions, including on the exceptional time slice.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

/-- Attenuation on the line terminating at (t,x,v). -/
def attenuation (k : Kernel) (f : Gas) (u t : ℝ) (x v : Vel) : ℝ :=
  Real.exp (-(∫ s in Icc u t, loss k f s (flight t s x v) v))

/-- Joint measurability of the collision frequency. -/
theorem loss_measurable (k : Kernel) {f : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)) :
    Measurable (fun z : ℝ × Vel × Vel => loss k f z.1 z.2.1 z.2.2) := by
  let F := fun z : (ℝ × Vel × Vel) × Vel =>
    ‖z.1.2.2 - z.2‖ ^ k.γ * f z.1.1 z.1.2.1 z.2
  have hm : Measurable F := by
    exact Measurable.mul (show Measurable (fun z : (ℝ × Vel × Vel) × Vel =>
      ‖z.1.2.2 - z.2‖ ^ k.γ) by fun_prop)
      (hf.comp (show Measurable (fun z : (ℝ × Vel × Vel) × Vel =>
        (z.1.1,z.1.2.1,z.2)) by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- A parameter-dependent integral with two measurable endpoints.
The convention is zero on reversed intervals. -/
theorem measurable_interval_integral {X : Type*} [MeasurableSpace X]
    {F : X × ℝ → ℝ} {a b : X → ℝ} (hF : Measurable F)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => ∫ s in Icc (a x) (b x), F (x,s)) := by
  let S := {z : X × ℝ | a z.1 ≤ z.2 ∧ z.2 ≤ b z.1}
  have hs : MeasurableSet S :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm := ((hF.indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  have he : (fun x => ∫ s in Icc (a x) (b x), F (x,s)) =
      (fun x => ∫ s, S.indicator F (x,s)) := by
    funext x
    exact (integral_indicator (μ := volume) (f := fun s => F (x,s))
      (show MeasurableSet (Icc (a x) (b x)) from measurableSet_Icc)).symm
  rw [he]
  exact hm

/-- Measurability jointly in both times and the two phase variables. -/
theorem attenuation_measurable (k : Kernel) {f : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)) :
    Measurable (fun z : ℝ × ℝ × Vel × Vel =>
      attenuation k f z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let F := fun z : (ℝ × ℝ × Vel × Vel) × ℝ =>
    loss k f z.2 (flight z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2) z.1.2.2.2
  have hm : Measurable F :=
    (loss_measurable k hf).comp (show Measurable (fun z : (ℝ × ℝ × Vel × Vel) × ℝ =>
      (z.2,flight z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2,z.1.2.2.2)) by
        unfold flight
        fun_prop)
  have h := measurable_interval_integral hm
    (show Measurable (fun z : ℝ × ℝ × Vel × Vel => z.1) from measurable_fst)
    (show Measurable (fun z : ℝ × ℝ × Vel × Vel => z.2.1) from measurable_fst.comp measurable_snd)
  exact h.neg.exp

/-- Joint measurability of the gain integrand with the collision
variables retained. -/
theorem gainTerm_measurable (k : Kernel) {f g : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2)) :
    Measurable (fun z : (ℝ × Vel × Vel) × CollisionSpace =>
      gainTerm k (f z.1.1 z.1.2.1) (g z.1.1 z.1.2.1) z.1.2.2 z.2) := by
  let X := (ℝ × Vel × Vel) × CollisionSpace
  have hm : Measurable (fun z : X => (z.1.2.2 - z.2.1, z.2.2)) :=
    (((measurable_snd.comp measurable_snd).comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hv : Measurable (fun z : X =>
      (z.1.1,z.1.2.1,postV z.1.2.2 z.2.1 z.2.2.val)) := by unfold postV; fun_prop
  have hw : Measurable (fun z : X =>
      (z.1.1,z.1.2.1,postW z.1.2.2 z.2.1 z.2.2.val)) := by unfold postW; fun_prop
  exact ((measurable_collisionWeight k).comp hm).mul ((hf.comp hv).mul (hg.comp hw))

/-- Measurability of Q⁺ jointly in time, position and velocity. -/
theorem gain_measurable (k : Kernel) {f g : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2)) :
    Measurable (fun z : ℝ × Vel × Vel => gain k f g z.1 z.2.1 z.2.2) :=
  ((gainTerm_measurable k hf hg).stronglyMeasurable.integral_prod_right'
    (ν := collisionMeasure)).measurable

/-- The two pointwise envelope bounds dominate the absolute value of
the bilinear gain integrand. -/
theorem gainTerm_bound (k : Kernel) {f g : Gas} {A B : ℝ} {s : ℝ} {y : Vel}
    (hf : ∀ w, |f s y w| ≤ A * envelope k s y w)
    (hg : ∀ w, |g s y w| ≤ B * envelope k s y w)
    (v : Vel) (z : CollisionSpace) :
    ‖gainTerm k (f s y) (g s y) v z‖ ≤ A * B *
      gainTerm k (envelope k s y) (envelope k s y) v z := by
  have hp := collisionWeight_nonneg k (v - z.1) z.2
  unfold gainTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_mul, mul_left_comm (A * B)]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_mul_mul_comm A B]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf _))

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- Every gas in the positive ball is nonnegative everywhere. -/
theorem GasBall.nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) : 0 ≤ f t x v :=
  (hf.2 t x v).1

/-- Pointwise upper bound on a gas in the ball. -/
theorem GasBall.le (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    f t x v ≤ R * envelope k t x v :=
  (hf.2 t x v).2

/-- Absolute value version of the weighted upper bound. -/
theorem GasBall.abs_le (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    |f t x v| ≤ R * envelope k t x v := by
  rw [abs_of_nonneg (hf.nonneg t x v)]
  exact hf.le t x v

/-- Upper bound in the time-restricted form of the line estimates. -/
theorem GasBall.bound_on (T : ℝ) (hf : GasBall k R f) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ R * envelope k s y w :=
  fun s _ => hf.abs_le s

/-- Specialisation of `GasBall.bound_on` to `[0,2]`. -/
theorem GasBall.bound (hf : GasBall k R f) :
    ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ R * envelope k s y w :=
  GasBall.bound_on 2 hf

/-- A ball containing a gas must have nonnegative radius. -/
theorem GasBall.radius_nonneg (hf : GasBall k R f) : 0 ≤ R :=
  nonneg_of_mul_nonneg_left ((hf.nonneg 0 0 0).trans (hf.le 0 0 0)) (envelope_pos k 0 0 0)

/-- Pointwise bound independent of time, position and velocity. -/
theorem GasBall.le_radius (hf : GasBall k R f) (t : ℝ) (x v : Vel) : f t x v ≤ R :=
  (hf.le t x v).trans (mul_le_of_le_one_right hf.radius_nonneg (envelope_le_one k t x v))

/-- The frequency is a measurable scalar field. -/
theorem GasBall.loss_measurable (hf : GasBall k R f) : BorelGas (loss k f) :=
  BoltzmannSoft.Plane.loss_measurable k hf.1

/-- Joint measurability of the gain on the positive ball. -/
theorem GasBall.gain_measurable (hf : GasBall k R f) : BorelGas (gain k f f) :=
  BoltzmannSoft.Plane.gain_measurable k hf.1 hf.1

/-- Nonnegativity of the loss frequency, with the usual integral convention at t = 1. -/
theorem GasBall.loss_nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    0 ≤ loss k f t x v :=
  integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg t x w)

/-- Nonnegativity of the gain on every velocity slice. -/
theorem GasBall.gain_nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    0 ≤ gain k f f t x v :=
  BoltzmannSoft.Plane.gain_nonneg k v (hf.nonneg t x) (hf.nonneg t x)

/-- The integrated loss of a nonnegative gas has the correct sign. -/
theorem integrated_loss_nonneg_on (T : ℝ) (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    0 ≤ ∫ s in Icc u t, loss k f s (flight t s x v) v := by
  apply setIntegral_nonneg measurableSet_Icc
  intro s hs
  exact integral_nonneg fun w =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn s (Icc_subset_Icc hu ht hs) _ w)

/-- Specialisation of `integrated_loss_nonneg_on` to `[0,2]`. -/
theorem integrated_loss_nonneg (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    0 ≤ ∫ s in Icc u t, loss k f s (flight t s x v) v :=
  integrated_loss_nonneg_on 2 k hn hu ht x v

/-- The damping factor is strictly positive. -/
theorem attenuation_pos (k : Kernel) (f : Gas) (u t : ℝ) (x v : Vel) :
    0 < attenuation k f u t x v := Real.exp_pos _

/-- The positive map has damping at most one. -/
theorem attenuation_le_one_on (T : ℝ) (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    attenuation k f u t x v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integrated_loss_nonneg_on T k hn hu ht x v))

/-- Specialisation of `attenuation_le_one_on` to `[0,2]`. -/
theorem attenuation_le_one (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    attenuation k f u t x v ≤ 1 :=
  attenuation_le_one_on 2 k hn hu ht x v

end BoltzmannSoft.Plane
