module

public import Landau.Maxwellian.Decay
public import Landau.Conservation.Translation
public import Landau.Construction.Equation

/-!
# Pointwise cancellation for the local Maxwellian

Section 1.1, following (1.1) (`eq:Landau`). The projected Hessian
divided by the Gaussian is unchanged by exchange of the two velocities.
The distributional second divergence of K then cancels the quadratic
reaction exactly. This proves the physical equation, including absolute
convergence of every collision matrix entry, for the example.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Landau.Maxwellian

open Conservation

/-- Hessian contracted with the Coulomb matrix at a single velocity pair. -/
def contracted (h : Vel → ℝ) (v w : Vel) : ℝ :=
  ∑ i, ∑ j, K (v - w) i j * second h i j v

private theorem contracted_eq (s : ℝ) (x v w : Vel) :
    contracted (slice s x) v w =
      (4 * s ^ 2 * form (K (v - w)) (x + s • v) (x + s • v) -
        2 * s ^ 2 * (K (v - w)).trace) * slice s x v := by
  let A := K (v - w)
  let q := x + s • v
  have he (i j : Fin 3) : A i j * second (slice s x) i j v =
      (4 * s ^ 2 * (A i j * q i * q j) -
        (if j = i then 2 * s ^ 2 * A i j else 0)) * slice s x v := by
    rw [second_eq, curvature]
    dsimp only [q]
    split <;> ring
  change ∑ i, ∑ j, A i j * second (slice s x) i j v = _
  simp only [he, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp [A, q, form, Matrix.trace, Finset.mul_sum]

private theorem projected_eq (s : ℝ) (x v w : Vel) :
    form (K (v - w)) (x + s • v) (x + s • v) =
    form (K (v - w)) (x + s • w) (x + s • w) := by
  have he : x + s • v = s • (v - w) + (x + s • w) := by
    rw [smul_sub]
    abel
  rw [he, form_add_left, form_smul_left, form_K_radial, mul_zero, zero_add,
    form_comm (K_isHermitian _), form_add_left, form_smul_left, form_K_radial, mul_zero, zero_add]

/-- The Gaussian paired with its contracted Hessian is symmetric. -/
theorem contracted_swap (s : ℝ) (x v w : Vel) :
    contracted (slice s x) v w * slice s x w =
    contracted (slice s x) w v * slice s x v := by
  rw [contracted_eq, contracted_eq, projected_eq, show w - v = -(v - w) by abel, K_neg]
  ring

private theorem integral_contracted {h : Vel → ℝ} (hh : Slice h) (v : Vel) :
    (∫ w, contracted h w v) = -(8 * Real.pi * h v) := by
  have hi (i j : Fin 3) := (hh.second i j).decays.integrable_K v i j
  unfold contracted
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    ← hh.field.div_div_K (ddf := second h) hh.field_first v]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

private theorem integral_contracted_mul {h : Vel → ℝ} (hh : Slice h) (v : Vel) :
    (∫ w, contracted h v w * h w) = diffusionTerm h v := by
  have he := hh.integral_partner .mass v
  simpa only [diffusionIntegrand, pairWeight, entry, Invariant.test, one_mul,
    contracted, Finset.sum_mul] using he

/-- Pointwise cancellation of both collision contributions for a Gaussian. -/
theorem collision_zero {t : ℝ} (ht : t < 1) (x v : Vel) :
    collision (maxwellian t x) v = 0 := by
  have hd := decay (sub_pos.mpr ht) x
  change diffusionTerm (slice (1 - t) x) v + 8 * Real.pi * slice (1 - t) x v ^ 2 = 0
  rw [← integral_contracted_mul hd]
  simp only [contracted_swap (1 - t) x v, integral_mul_const, integral_contracted hd]
  ring

/-- Absolute convergence of all entries of the matrix for the local Maxwellian. -/
theorem finiteCollision {t : ℝ} (ht : t < 1) (x v : Vel) : FiniteCollision (maxwellian t x) v :=
  (decay (sub_pos.mpr ht) x).value.decays.finiteCollision v

/-- The full equation (1.1), with both sides vanishing along every trajectory. -/
theorem equation : LandauEquation maxwellian := by
  refine ⟨fun _ ht => finiteCollision ht.2, ?_⟩
  intro t ht x v
  rw [collision_zero ht.2]
  exact (transport_zero x v t).hasDerivWithinAt

end Landau.Maxwellian
