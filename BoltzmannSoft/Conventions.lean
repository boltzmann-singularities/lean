module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.NormNum

/-!
# Soft potentials and the focusing datum

In §1, equations `eq:be` (1.1) and `eq:datum` (1.2), space and velocity
are copies of `Vel`. The functions of `Gas` are defined at all real times.
The assertion of the equation is restricted to the stated interval.
The amplitude d is ε, `degree` is p, `widthExponent` is a, `profile` is
B(V) and `width` is D(V). `Kernel.b` uses the even part of a general
normalised angular density. For γ < 0 Lean assigns the value zero to
the speed factor on the velocity diagonal, a Lebesgue null set.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BoltzmannSoft

/-- Three-dimensional position and velocity space with the Euclidean norm. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Time, position and velocity are separate arguments. -/
abbrev Gas := ℝ → Vel → Vel → ℝ

/-- A measurable nonnegative angular cutoff in the normalisation of (1.1).
Only its values on the cosine interval are relevant. -/
structure AngularKernel where
  /-- Raw angular density, before symmetrisation. -/
  density : ℝ → ℝ
  /-- Borel representative of the density. -/
  measurable : Measurable density
  /-- Nonnegativity of the representative. -/
  nonneg : ∀ μ, 0 ≤ density μ
  /-- The integral against the uniform law on the cosine interval is one. -/
  integral : (∫ μ in Set.Icc (-1 : ℝ) 1, density μ) = 2

/-- Isotropic scattering is admissible. -/
def AngularKernel.isotropic : AngularKernel where
  density := fun _ => 1
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  integral := by norm_num [Real.volume_real_Icc]

/-- Parameters for the equation and the time range in Theorem 1.
Increasing a prescribed finite endpoint to at least two lets us work
with one fixed neighbourhood of the focus for all kernels. -/
structure Kernel where
  /-- Relative speed exponent. -/
  γ : ℝ
  /-- Local integrability of the speed factor. -/
  gt_neg_three : -3 < γ
  /-- Soft potential. -/
  neg : γ < 0
  /-- Finite time horizon used when γ ≤ −2. -/
  T : ℝ
  /-- The estimates on the slab through time two are always available. -/
  two_le : 2 ≤ T
  /-- Arbitrary normalised cutoff. -/
  angular : AngularKernel

/-- Upper bound on the relative speed exponent. -/
theorem Kernel.nonpos (k : Kernel) : k.γ ≤ 0 := k.neg.le

/-- A convenient weaker upper bound in profile comparisons. -/
theorem Kernel.le_one (k : Kernel) : k.γ ≤ 1 := k.nonpos.trans zero_le_one

/-- The symmetrised density from §1.1. -/
def Kernel.b (k : Kernel) (μ : ℝ) : ℝ :=
  (k.angular.density μ + k.angular.density (-μ)) / 2

/-- The even part is measurable. -/
theorem Kernel.b_measurable (k : Kernel) : Measurable k.b :=
  (k.angular.measurable.add (k.angular.measurable.comp measurable_neg)).div_const _

/-- Symmetrisation preserves the sign. -/
theorem Kernel.b_nonneg (k : Kernel) (μ : ℝ) : 0 ≤ k.b μ :=
  div_nonneg (add_nonneg (k.angular.nonneg _) (k.angular.nonneg _)) (by norm_num)

/-- Interchanging the two outgoing velocities leaves the weight unchanged. -/
theorem Kernel.b_even (k : Kernel) (μ : ℝ) : k.b (-μ) = k.b μ := by
  simp only [b, neg_neg, add_comm]

/-- Reflection preserves the angular normalisation. -/
theorem Kernel.b_integral (k : Kernel) : (∫ μ in Set.Icc (-1 : ℝ) 1, k.b μ) = 2 := by
  have hn : (∫ μ in Set.Icc (-1 : ℝ) 1, k.angular.density (-μ)) = 2 := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) k.angular.density
    rw [neg_neg, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc] at h
    exact h.trans k.angular.integral
  have hi : IntegrableOn k.angular.density (Set.Icc (-1 : ℝ) 1) := by
    by_contra hh
    exact (by norm_num : (2 : ℝ) ≠ 0) (k.angular.integral.symm.trans (integral_undef hh))
  have hj : IntegrableOn (fun μ => k.angular.density (-μ)) (Set.Icc (-1 : ℝ) 1) := by
    by_contra hh
    exact (by norm_num : (2 : ℝ) ≠ 0) (hn.symm.trans (integral_undef hh))
  unfold b
  rw [integral_div, integral_add hi hj, hn, k.angular.integral]
  norm_num

/-- Normalisation rules out the default integral of a nonintegrable function. -/
theorem Kernel.b_integrable (k : Kernel) : IntegrableOn k.b (Set.Icc (-1 : ℝ) 1) := by
  by_contra hh
  exact (by norm_num : (2 : ℝ) ≠ 0) (k.b_integral.symm.trans (integral_undef hh))

/-- Admissible upper endpoints. For γ > −2 every finite time is allowed. -/
def inTime (k : Kernel) (t : ℝ) : Prop := -2 < k.γ ∨ t ≤ k.T

/-- Restriction of the time interval. -/
theorem inTime.mono {k : Kernel} {s t : ℝ} (ht : inTime k t) (hs : s ≤ t) : inTime k s :=
  ht.imp_right (hs.trans ·)

/-- Time two is covered by every kernel. -/
theorem inTime_two (k : Kernel) : inTime k 2 := Or.inr k.two_le

/-- Before focusing the interval constraint is automatic. -/
theorem inTime_one (k : Kernel) : inTime k 1 := (inTime_two k).mono (by norm_num)

/-- Exponent p of the critical tail. -/
def degree (k : Kernel) : ℝ := 3 + k.γ

/-- Exponent a of D in the revised manuscript. -/
def widthExponent (k : Kernel) : ℝ := (2 - k.γ) / 3

/-- Critical radial exponent, positive by the soft-potential hypothesis. -/
theorem degree_pos (k : Kernel) : 0 < degree k := by
  unfold degree
  linarith [k.gt_neg_three]

/-- Concentration becomes stronger as the speed increases. -/
theorem widthExponent_pos (k : Kernel) : 0 < widthExponent k := by
  unfold widthExponent
  linarith [k.neg]

/-- Decay exponent fixed immediately after the proof of `eq:line`. -/
def kappa (k : Kernel) : ℝ := min 1 (degree k) / 2

/-- The decay exponent is strictly positive. -/
theorem kappa_pos (k : Kernel) : 0 < kappa k :=
  half_pos (lt_min zero_lt_one (degree_pos k))

/-- Strict inequalities needed for the line estimate. -/
theorem kappa_lt (k : Kernel) : kappa k < min 1 (degree k) :=
  half_lt_self (lt_min zero_lt_one (degree_pos k))

/-- Relative speed factor at zero incoming velocity. -/
def speed (k : Kernel) (w : Vel) : ℝ := ‖w‖ ^ k.γ

/-- Measurability holds even though the factor is singular at zero. -/
theorem speed_measurable (k : Kernel) : Measurable (speed k) := by
  unfold speed
  fun_prop

/-- The speed weight is nonnegative, also with the chosen diagonal convention. -/
theorem speed_nonneg (k : Kernel) (v : Vel) : 0 ≤ speed k v :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- Japanese bracket U. -/
def bracket (w : Vel) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)

/-- The critical tail B(U), including the logarithmic correction. -/
def profile (k : Kernel) (w : Vel) : ℝ :=
  1 / (bracket w ^ degree k * Real.log (Real.exp 1 + bracket w) ^ (9/10 : ℝ))

/-- Concentration factor D(U). -/
def width (k : Kernel) (w : Vel) : ℝ :=
  bracket w ^ widthExponent k * Real.log (Real.exp 1 + bracket w) ^ (1/24 : ℝ)

/-- Initial datum `eq:datum`. -/
def datum (k : Kernel) (d : ℝ) (x v : Vel) : ℝ :=
  d * profile k v * Real.exp (-((1 + width k v ^ 2) * ‖x + v‖ ^ 2))

/-- Free solution evaluated on the characteristic ending at (t,x,v). -/
def free (k : Kernel) (d : ℝ) (t : ℝ) (x v : Vel) : ℝ :=
  datum k d (x - t • v) v

/-- Frequency in `eq:be` at x = v = 0. -/
def frequency (k : Kernel) (f : Gas) (t : ℝ) : ℝ :=
  ∫ w : Vel, speed k w * f t 0 w

/-- The density of a velocity slice. -/
def density (f : Gas) (t : ℝ) (x : Vel) : ℝ := ∫ w : Vel, f t x w

/-- The profile is strictly positive, even at zero velocity. -/
theorem profile_pos (k : Kernel) (w : Vel) : 0 < profile k w := by
  have hb : 0 < bracket w := by unfold bracket; positivity
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hl : 0 < Real.log (Real.exp 1 + bracket w) := Real.log_pos (by linarith)
  unfold profile
  positivity

/-- Strict positivity in `eq:datum`. -/
theorem datum_pos {d : ℝ} (hd : 0 < d) (k : Kernel) (x v : Vel) :
    0 < datum k d x v :=
  mul_pos (mul_pos hd (profile_pos k v)) (Real.exp_pos _)

/-- The lower barrier on the stationary trajectory never decays. -/
theorem free_zero (k : Kernel) (d t : ℝ) :
    free k d t 0 0 = d * profile k 0 := by
  simp [free, datum]

/-- Each fixed incoming velocity focuses as t tends to 1.
No estimate uniform over the entire velocity space is used here. -/
theorem free_at_one (k : Kernel) (d : ℝ) (w : Vel) :
    free k d 1 0 w = d * profile k w := by
  simp [free, datum]

end BoltzmannSoft
