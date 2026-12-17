module

public import Boltzmann.Data.Tail
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform integrability of the transported weights

In `eq:data` (1.2) and §5, a shear separates the two brackets in the envelope. It
preserves Lebesgue measure and turns the weights into time-independent dominating
functions. The shear and its measure-preserving proof are adapted from
`BoltzmannBlowup/Conservation/Transport.lean` in the earlier focusing
formalisation. We use them for arbitrary Banach-valued integrands.

The main results are `measurePreserving_flight_shear`, `W_shear`, `integrable_W`
and `integral_W`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set

/-- The measurable equivalence given by free flight for time t. -/
def flightShear (t : ℝ) : Vel × Vel ≃ᵐ Vel × Vel where
  toFun z := (z.1 + t • z.2, z.2)
  invFun z := (z.1 - t • z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by change Measurable (fun z : Vel × Vel => (z.1 + t • z.2, z.2)); fun_prop
  measurable_invFun := by change Measurable (fun z : Vel × Vel => (z.1 - t • z.2, z.2)); fun_prop

/-- Free flight preserves the six-dimensional Lebesgue measure. -/
theorem measurePreserving_flight_shear (t : ℝ) :
    MeasurePreserving (fun z : Vel × Vel => (z.1 + t • z.2, z.2)) volume volume := by
  have hi : MeasurePreserving (@id Vel) volume volume := ⟨measurable_id, Measure.map_id⟩
  have hs : MeasurePreserving (@Prod.swap Vel Vel) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h := hi.skew_product (μc := (volume : Measure Vel)) (μd := volume)
    (g := fun v x => x + t • v) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ (fun v => map_add_right_eq_self volume (t • v)))
  exact hs.comp (h.comp hs)

/-- Change of coordinates in a phase-space integral. -/
theorem integral_flight_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (F : Vel × Vel → E) :
    (∫ z : Vel × Vel, F (z.1 + t • z.2, z.2)) = ∫ z, F z :=
  (measurePreserving_flight_shear t).integral_comp (flightShear t).measurableEmbedding F

/-- Absolute integrability is unchanged by transport. -/
theorem integrable_flight_shear_iff {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (F : Vel × Vel → E) :
    Integrable (fun z : Vel × Vel => F (z.1 + t • z.2, z.2)) ↔ Integrable F :=
  (measurePreserving_flight_shear t).integrable_comp_emb (flightShear t).measurableEmbedding

/-- The transported variable returns the original coordinate in the sheared frame. -/
theorem Y_shear (t : ℝ) (x v : Vel) : Y t (x + (t - 1) • v) v = x := by
  rw [Y, add_assoc, ← add_smul, show t - 1 + (1 - t) = 0 by ring, zero_smul, add_zero]

/-- The sheared weight separates into two independent factors. -/
theorem W_shear (p t : ℝ) (x v : Vel) :
    W p t (x + (t - 1) • v) v = bracket x ^ (-m p) * bracket v ^ (-p) := by
  rw [W, H, Y_shear, mul_comm]

/-- The transported weight never vanishes. -/
theorem W_pos (p t : ℝ) (x v : Vel) : 0 < W p t x v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- The weight is bounded by one throughout the slab and beyond. -/
theorem W_le_one {p : ℝ} (hp : 0 ≤ p) (t : ℝ) (x v : Vel) : W p t x v ≤ 1 := by
  have hm : 0 ≤ m p := by unfold m; linarith
  have hH : 1 ≤ H t x v := one_le_bracket _
  unfold W
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos v).le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hH (neg_nonpos.mpr hm))).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (neg_nonpos.mpr hp))

/-- Absolute integrability of the weight for every time. -/
theorem integrable_W {p : ℝ} (hp : 3 < p) (t : ℝ) :
    Integrable (fun z : Vel × Vel => W p t z.1 z.2) := by
  rw [← integrable_flight_shear_iff (t - 1)]
  simp only [W_shear]
  exact (integrable_bracket_rpow_neg (show 3 < m p by unfold m; linarith)).mul_prod
    (integrable_bracket_rpow_neg hp)

/-- The exact spatial and velocity factorisation of the integral. -/
theorem integral_W (p t : ℝ) :
    (∫ z : Vel × Vel, W p t z.1 z.2) =
      (∫ x : Vel, bracket x ^ (-m p)) * ∫ v : Vel, bracket v ^ (-p) := by
  rw [← integral_flight_shear (t - 1)]
  simp only [W_shear]
  exact integral_prod_mul (fun x : Vel => bracket x ^ (-m p)) (fun v : Vel => bracket v ^ (-p))

end Boltzmann
