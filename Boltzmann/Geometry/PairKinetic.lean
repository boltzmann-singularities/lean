module

public import Boltzmann.Geometry.Ordinary
public import Mathlib.MeasureTheory.Group.Prod

/-!
# A velocity majorant for the symmetric weak form

Section 5 (`sec:limit`), symmetric weak formulation of `eq:boltz`.
After integrating both spatial tails the kernel gains 1/(1+r). This
allows the full quadratic Taylor bound for a smooth compact test even
when γ = 1, without having to split off the grazing angular region.

See `Geometry.integrable_pairKinetic` and `Geometry.pairKinetic_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set

/-- A local singularity and two second-moment terms. -/
def pairKinetic (p γ : ℝ) (v w : Vel) : ℝ :=
  bracket v ^ (-p) * localKernel γ (w - v) +
    bracket v ^ (-(p - 2)) * bracket w ^ (-p) +
    bracket v ^ (-p) * bracket w ^ (-(p - 2))

/-- The velocity majorant is nonnegative. -/
theorem pairKinetic_nonneg (p γ : ℝ) (v w : Vel) : 0 ≤ pairKinetic p γ v w := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have h := localKernel_nonneg γ (w - v)
  unfold pairKinetic
  positivity

/-- Integrability requires only p > 5 and γ > −3. -/
theorem integrable_pairKinetic {p γ : ℝ} (hp : 5 < p) (hγ : -3 < γ) :
    Integrable (Function.uncurry (pairKinetic p γ)) (volume.prod volume) := by
  have h₀ := integrable_bracket_rpow_neg (by linarith : 3 < p)
  have h₂ := integrable_bracket_rpow_neg (by linarith : 3 < p - 2)
  have hi := h₀.mul_prod (integrable_localKernel hγ)
  have hl := ((measurePreserving_prod_sub volume volume).integrable_comp
    hi.aestronglyMeasurable).mpr hi
  exact (hl.add (h₂.mul_prod h₀)).add (h₀.mul_prod h₂)


private theorem kinetic_tail_sq (p : ℝ) (v : Vel) :
    bracket v ^ (-(p - 2)) = bracket v ^ (-p) * bracket v ^ 2 := by
  rw [show -(p - 2) = -p + 2 by ring, Real.rpow_add (bracket_pos _), Real.rpow_two]

private theorem pair_frequency {γ : ℝ} (hγ : γ ≤ 1) (v w : Vel) :
    ‖v - w‖ ^ γ * (1 + ‖v - w‖ ^ 2) / (1 + ‖v - w‖) ≤
      2 * localKernel γ (w - v) + 2 * (bracket v ^ 2 + bracket w ^ 2) := by
  have hr := norm_nonneg (v - w)
  rcases lt_or_ge ‖v - w‖ 1 with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hh : ‖w - v‖ < 1 := by rw [norm_sub_rev]; exact h
    rw [localKernel, indicator_of_mem (by simpa using hh), norm_sub_rev w v]
    have hs : 1 + ‖v - w‖ ^ 2 ≤ 2 * (1 + ‖v - w‖) := by nlinarith
    rw [div_le_iff₀ (by positivity), mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (localKernel_nonneg _ _))
    have hv := norm_nonneg v
    have hw := norm_nonneg w
    have hs : 1 + ‖v - w‖ ^ 2 ≤ 2 * (bracket v ^ 2 + bracket w ^ 2) := by
      rw [bracket_sq, bracket_sq]
      nlinarith [pow_le_pow_left₀ hr (norm_sub_le v w) 2, sq_nonneg (‖v‖ - ‖w‖)]
    have hk := (Real.rpow_le_rpow_of_exponent_le h hγ).trans_eq (Real.rpow_one _)
    apply le_trans _ hs
    rw [div_le_iff₀ (by positivity), mul_comm (‖_‖ ^ γ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


/-- Integration in the spatial variables leaves only an integrable
two-velocity majorant. -/
theorem pairKinetic_bound {p γ : ℝ} (hp : 0 ≤ p) (hγ : γ ≤ 1) (v w : Vel) :
    ‖v - w‖ ^ γ * (1 + ‖v - w‖ ^ 2) / (1 + ‖v - w‖) *
      (bracket v ^ (-p) * bracket w ^ (-p)) ≤ 2 * pairKinetic p γ v w := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hl := localKernel_nonneg γ (w - v)
  have h₁ := mul_le_of_le_one_right (show 0 ≤ bracket v ^ (-p) * localKernel γ (w - v)
    by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket w) (neg_nonpos.mpr hp))
  apply (mul_le_mul_of_nonneg_right (pair_frequency hγ v w) (by positivity)).trans
  rw [pairKinetic, kinetic_tail_sq, kinetic_tail_sq]
  linarith only [h₁]

end Boltzmann.Geometry
