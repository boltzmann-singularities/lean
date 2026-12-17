module

public import Boltzmann.Data.Energy
public import Boltzmann.Data.Moments

/-!
# Absolute entropy and the spatial second moment

In §5, Theorem 1 (`theo:main` (i)), the negative entropy is controlled by the
spatial and velocity moments and an integrable Gaussian. The estimate below
retains the factor exp(−1) in the manuscript. The resulting integrated bound is
uniform for every nonnegative family controlled by the same envelope. The proof
using log x ≤ x−1 is adapted from the earlier `BoltzmannBlowup/Data/Entropy.lean`
on the focusing branch.

The main estimates are `neg_entropy_le`, `spatial_moment_of_W` and
`absolute_entropy_of_W`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set
open scoped Real

/-- The negative part of the entropy density, also valid at zeros. -/
theorem neg_entropy_le {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    max (-(r * Real.log r)) 0 ≤ A * r + Real.exp (-1 - A) := by
  refine max_le ?_ (by positivity)
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_mul, neg_zero]
    positivity
  have he := Real.exp_pos (-1 - A)
  have hl := Real.log_le_sub_one_of_pos (div_pos he h)
  rw [Real.log_div he.ne' h.ne', Real.log_exp] at hl
  have hz := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul (Real.exp (-1 - A) / r), div_mul_cancel₀ _ h.ne'] at hz
  linarith only [hz]

/-- Both signs of the entropy are dominated by a quadratic moment and a Gaussian. -/
theorem entropy_pointwise {r A : ℝ} (hr : 0 ≤ r) (hu : r ≤ A) (z : Vel × Vel) :
    r * |Real.log r| ≤ (A + 1) * (quadraticWeight z * r) +
      Real.exp (-(‖z.1‖ ^ 2)) * Real.exp (-(‖z.2‖ ^ 2)) := by
  have hA := hr.trans hu
  have hg := Real.exp_le_exp.mpr
    (show -1 - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ -(‖z.1‖ ^ 2) + -(‖z.2‖ ^ 2) by linarith)
  have hlo := (le_max_left _ _).trans (neg_entropy_le hr
    (show 0 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 by positivity))
  have hhi := mul_le_mul_of_nonneg_left ((Real.log_le_self hr).trans hu) hr
  have hqr := le_mul_of_one_le_left hr (one_le_quadraticWeight z)
  have hq := mul_le_mul_of_nonneg_left hqr hA
  rw [← Real.exp_add, show r * |Real.log r| = |r * Real.log r| by
    rw [abs_mul, abs_of_nonneg hr], abs_le]
  constructor
  · unfold quadraticWeight at *
    linarith only [hlo, hg, hq, hr, mul_nonneg hA hr]
  · linarith only [hhi, hq, hr, hqr, Real.exp_pos (-(‖z.1‖ ^ 2) + -(‖z.2‖ ^ 2))]

/-- Uniform bound for the spatial second moment. -/
theorem spatial_moment_of_W {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {g : Vel × Vel → ℝ} (hg : Measurable g)
    (hn : ∀ z, 0 ≤ g z) (hW : ∀ x v, g (x, v) ≤ A * W p t x v) :
    Integrable (fun z => ‖z.1‖ ^ 2 * g z) ∧
    (∫ z, ‖z.1‖ ^ 2 * g z) ≤ A * 16 * weightMass (p - 2) := by
  have hi := quadratic_moment_of_W hp hA ht hg
    (fun x v => (abs_of_nonneg (hn _)).trans_le (hW x v))
    (ψ := fun z => ‖z.1‖ ^ 2) (by fun_prop) (fun z => by
      rw [abs_of_nonneg (sq_nonneg _), quadraticWeight]
      linarith only [sq_nonneg ‖z.2‖])
  simpa only [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn _))] using hi

/-- The absolute entropy constant for a family bounded by A times the weight. -/
def entropyBound (p A : ℝ) : ℝ :=
  (A + 1) * (A * 16 * weightMass (p - 2)) + π ^ (3 / 2 : ℝ) * π ^ (3 / 2 : ℝ)

/-- Uniform absolute entropy bound, using no information on the evolution law. -/
theorem absolute_entropy_of_W {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {g : Vel × Vel → ℝ} (hg : Measurable g)
    (hn : ∀ z, 0 ≤ g z) (hW : ∀ x v, g (x, v) ≤ A * W p t x v) :
    Integrable (fun z => g z * |Real.log (g z)|) ∧
    (∫ z, g z * |Real.log (g z)|) ≤ entropyBound p A := by
  have hQ (z : Vel × Vel) : 0 ≤ quadraticWeight z :=
    zero_le_one.trans (one_le_quadraticWeight z)
  have hi := quadratic_moment_of_W hp hA ht hg
    (fun x v => (abs_of_nonneg (hn _)).trans_le (hW x v))
    (ψ := quadraticWeight) (by unfold quadraticWeight; fun_prop)
    (fun z => le_of_eq (abs_of_nonneg (hQ z)))
  simp only [abs_of_nonneg (mul_nonneg (hQ _) (hn _))] at hi
  have hJ := hi.1.const_mul (A + 1)
  have hG := integrable_gaussian.mul_prod integrable_gaussian
  have hu (z : Vel × Vel) : g z ≤ A := (hW z.1 z.2).trans
    (mul_le_of_le_one_right hA (W_le_one (by linarith) _ _ _))
  have hle (z : Vel × Vel) := entropy_pointwise (hn z) (hu z) z
  have he : Integrable (fun z => g z * |Real.log (g z)|) :=
    (hJ.add hG).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (mul_nonneg (hn z) (abs_nonneg _))).trans_le (hle z))
  refine ⟨he, (integral_mono he (hJ.add hG) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hJ hG, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : Vel => Real.exp (-(‖x‖ ^ 2))) (fun v : Vel => Real.exp (-(‖v‖ ^ 2))),
    integral_gaussian]
  exact add_le_add (mul_le_mul_of_nonneg_left hi.2 (by positivity)) le_rfl

end Boltzmann
