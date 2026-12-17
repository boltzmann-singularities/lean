module

public import Boltzmann.Data.Povzner.Pair
public import Boltzmann.Data.Povzner.Mode
public import Boltzmann.Data.Moments
public import Boltzmann.Collision.Weak

/-!
# Applying the bounded weak identity on a time slice

Only the zeroth-order estimate from `eq:uniform` (4.6) is needed here. Absolute
convergence of the weighted pair integral for a bounded test follows from
`fixed_frequency`. Integrability of the collision source itself is needed only on
almost every time slice.

The hypotheses are collected in `Slice`. Its results include `Slice.frequency`,
`Slice.integrable_cap` and `Slice.majorant_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter Set

/-- The data on a time slice needed for the moment estimates. -/
structure Slice (p γ j A t : ℝ) (f : Vel → Vel → ℝ) : Prop where
  /-- Admissible decay exponent. -/
  p_gt : 5 < p
  /-- Soft potential condition. -/
  γ_gt : -3 < γ
  /-- Hard potential condition. -/
  γ_le : γ ≤ 1
  /-- Positive radial regularisation. -/
  j_pos : 0 < j
  /-- Time in the closed slab. -/
  time : t ∈ Icc (0 : ℝ) 2
  /-- Nonnegative amplitude. -/
  amplitude : 0 ≤ A
  /-- Joint phase measurability. -/
  measurable : Measurable (Function.uncurry f)
  /-- Nonnegative gas. -/
  nonneg : ∀ x v, 0 ≤ f x v
  /-- Zeroth-order upper estimate. -/
  bound : ∀ x v, f x v ≤ A * W p t x v

/-- The fixed-cutoff majorant assigning all the weight to the first particle. -/
def majorant (a : ℝ → ℝ) (μ : Measure ℝ) (n : ℕ) (f ψ : Vel → Vel → ℝ) (z : Pair) : ℝ :=
  capConst n μ * (pairDensity a f z * ψ z.1 z.2.1)

namespace Slice

variable {p γ j A t : ℝ} {f : Vel → Vel → ℝ}

/-- Measurability in velocity. -/
theorem measurable_at (h : Slice p γ j A t f) (x : Vel) : Measurable (f x) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

/-- Uniform velocity decay. -/
theorem tail (h : Slice p γ j A t f) (x v : Vel) : f x v ≤ A * bracket v ^ (-p) :=
  (h.bound x v).trans (mul_le_mul_of_nonneg_left
    (W_le_tail (by linarith [h.p_gt]) t x v) h.amplitude)

/-- Velocity integrability at each position. -/
theorem integrable_at (h : Slice p γ j A t f) (x : Vel) : Integrable (f x) := by
  have hi := (integrable_bracket_rpow_neg (show 3 < p by linarith [h.p_gt])).const_mul A
  apply hi.mono' (h.measurable_at x).aestronglyMeasurable
  exact Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (h.nonneg x v)]; exact h.tail x v

/-- Fixed-regularisation collision frequency on each velocity fibre. -/
theorem frequency (h : Slice p γ j A t f) (x v : Vel) :
    IntegralBound (fun w => radialApprox γ j ‖v - w‖ * f x w) (A * fixedConst p γ j) volume :=
  fixed_frequency h.γ_gt h.j_pos (by linarith [h.p_gt]) h.amplitude
    (h.measurable_at x) (h.nonneg x) (h.tail x) v

/-- Nonnegativity of the pair density. -/
theorem pair_nonneg (h : Slice p γ j A t f) (z : Pair) :
    0 ≤ pairDensity (radialApprox γ j) f z :=
  pairDensity_nonneg (fun _ => radialApprox_nonneg _ h.j_pos) h.nonneg z

/-- The first velocity moment has a fixed bound at every time. -/
theorem first (h : Slice p γ j A t f) :
    IntegralBound (fun z : Vel × Vel => bracket z.2 * f z.1 z.2)
      (A * weightMass (p - 1)) volume := by
  have hp : 3 < p - 1 := by linarith [h.p_gt]
  have hi : IntegralBound (fun z : Vel × Vel => W (p - 1) t z.1 z.2)
      (weightMass (p - 1)) volume := ⟨integrable_W hp t, (integral_W _ _).le⟩
  refine (hi.const_mul h.amplitude).mono
    ((show Measurable (fun z : Vel × Vel => bracket z.2) by unfold bracket; fun_prop).mul h.measurable)
    (fun z => mul_nonneg (bracket_pos _).le (h.nonneg _ _)) ?_
  rintro ⟨x, v⟩
  apply (mul_le_mul_of_nonneg_left (h.bound x v) (bracket_pos v).le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h.amplitude
  have hh : 0 < H t x v := bracket_pos _
  unfold W
  rw [← mul_assoc, show -(p - 1) = 1 + -p by ring, Real.rpow_add (bracket_pos _), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by unfold m; linarith))
    (mul_nonneg (bracket_pos _).le (Real.rpow_nonneg (bracket_pos _).le _))

/-- The finite-level test times the density is integrable. -/
theorem integrable_cap (h : Slice p γ j A t f) (d : Mode) (n : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z : Vel × Vel => d.cap n T t z.1 z.2 * f z.1 z.2) := by
  have h₁ := (integrable_W (show 3 < p by linarith [h.p_gt]) t).const_mul A
  refine (h₁.const_mul T).mono' ((d.measurable_cap n T t).mul h.measurable).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg _ _)]
  exact mul_le_mul (capped_abs_le _ hT _ _ _) (h.bound _ _) (h.nonneg _ _) hT

/-- Integrable majorant at fixed angular and radial cutoffs. The moment
test itself need not be bounded once its product with the gas is integrable. -/
theorem majorant_bound (h : Slice p γ j A t f) (μ : Measure ℝ) (n : ℕ)
    {ψ : Vel → Vel → ℝ} (hm : Measurable (Function.uncurry ψ)) (hn : ∀ x v, 0 ≤ ψ x v)
    (hi : Integrable (fun z : Vel × Vel => ψ z.1 z.2 * f z.1 z.2)) :
    IntegralBound (majorant (radialApprox γ j) μ n f ψ)
      (capConst n μ * (A * fixedConst p γ j * pairing f ψ)) volume := by
  have hk := mul_nonneg h.amplitude (fixedConst_nonneg p γ h.j_pos)
  have hpm : Measurable (fun z : Pair =>
      pairDensity (radialApprox γ j) f z * ψ z.1 z.2.1) :=
    (measurable_pairDensity (measurable_radial γ j) h.measurable).mul
      (hm.comp (measurable_fst.prodMk measurable_snd.fst))
  have hb := hi.const_mul (A * fixedConst p γ j)
  have hh (x v : Vel) : IntegralBound
      (fun w => pairDensity (radialApprox γ j) f (x, v, w) * ψ x v)
      (A * fixedConst p γ j * (ψ x v * f x v)) volume := by
    have h₀ := (h.frequency x v).const_mul (mul_nonneg (hn x v) (h.nonneg x v))
    convert h₀ using 1
    · funext w
      simp only [pairDensity]
      ring
    · ring
  have hi' := pair_bound hpm (fun z => mul_nonneg (h.pair_nonneg _) (hn _ _)) hb hh
  rw [integral_const_mul] at hi'
  exact hi'.const_mul (capConst_nonneg n μ)

end Slice
end Boltzmann.Povzner
