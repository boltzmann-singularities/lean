module

public import Boltzmann.Data.CutoffNorm
public import Boltzmann.Data.Schwartz

/-!
# Schwartz maps for the truncated data

For the corollary in §6, `truncatedSchwartz` constructs an actual Schwartz map
for the free profile at each time. The argument uses the phase interpolation after
`eq:mom` (5.1), with the moments bounded directly by the two Gaussian factors. In
particular the conclusion at time zero is independent of the construction of a
nonlinear solution.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set MeasureTheory Povzner Geometry
open scoped ContDiff

variable {p ε R : ℝ}

private theorem model_derivative_bound (hp : 5 < p) (he : 0 < ε) (τ : ℝ) (j : ℕ) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j (Initial.model p ε τ) t x v‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := phaseD_envelope
    (fun (i : Ioi (0 : ℝ) × ℝ) t x v => mul_nonneg i.1.property.le (W_pos p t x v).le)
    (F := fun i => Initial.model p i.1 i.2)
    (fun _ t _ => Initial.model_smooth _ _ _ t) (Initial.model_envelope hp) j
  refine ⟨C * ε, fun t ht x v => ?_⟩
  apply (hb (⟨ε, he⟩, τ) t ht x v).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg hC he.le)
    (W_le_one (by linarith) _ _ _)

private theorem model_rapid_of_weight (hp : 5 < p) (he : 0 < ε) (τ : ℝ) (d : Mode)
    (hb : ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t x v,
      d.weight t x v ^ j * Initial.model p ε τ t x v ≤ D * W p t x v) :
    Rapid (Initial.model p ε τ) d.weight := by
  have hn (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
      0 ≤ Initial.model p ε τ t x v :=
    (mul_pos (Real.exp_pos _) (free_pos p he _ _ _)).le
  refine rapid_of_moments d hn (fun t _ => Initial.model_smooth _ _ _ t)
    (model_derivative_bound hp he τ) ?_
  intro j
  obtain ⟨D, hD, hd⟩ := hb j
  refine ⟨D * weightMass p, fun t ht => ?_⟩
  have hi : IntegralBound (fun z : Vel × Vel => W p t z.1 z.2) (weightMass p) volume :=
    ⟨integrable_W (by linarith) t, (integral_W p t).le⟩
  exact (hi.const_mul hD).mono
    (((d.measurable_weight t).pow_const j).mul
      (Initial.model_smooth p ε τ t).continuous.measurable)
    (fun z => mul_nonneg (pow_nonneg (d.weight_pos t z.1 z.2).le j) (hn _ ht _ _))
    (fun z => hd t z.1 z.2)

/-- All the phase derivatives of the free density, with or without
a velocity cutoff, have rapid decay in H. -/
theorem Initial.model_rapid_H (hp : 5 < p) (he : 0 < ε) (τ : ℝ) :
    Rapid (Initial.model p ε τ) H := by
  apply model_rapid_of_weight hp he τ .spatial
  intro j
  refine ⟨spatialCoeff p j * ε, mul_nonneg (Real.exp_pos _).le he.le, fun t x v => ?_⟩
  apply le_trans _ (spatial_free hp he.le j t x v)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (free_pos p he t x v).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Initial.cutoffPower_nonneg τ (x, v)))))
    (pow_nonneg (bracket_pos _).le j)

/-- At each positive radius the free truncated profile has rapid decay
jointly in x and v, with uniformity over the time slab. -/
theorem truncated_rapid (hp : 5 < p) (he : 0 < ε) (hR : 0 < R) :
    Rapid (truncated p ε R) (fun _ x v => phaseRadius (x, v)) := by
  rw [← Initial.model_inv]
  refine (Initial.model_rapid_H hp he R⁻¹).phase ?_
  rw [← Mode.weight_velocity]
  apply model_rapid_of_weight hp he R⁻¹ .velocity
  rw [Initial.model_inv, Mode.weight_velocity]
  intro j
  exact ⟨Povzner.velocityCoeff p R j * ε, by unfold Povzner.velocityCoeff freeBound; positivity,
    velocity_truncated hp he hR j⟩

/-- A Schwartz representative of each truncated free profile. -/
def truncatedSchwartz (hp : 5 < p) (he : 0 < ε) (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : SchwartzMap (Vel × Vel) ℝ :=
  (truncated_rapid hp he hR).schwartz ht (truncated_phase_smooth _ _ _ t)

/-- The Schwartz representative agrees pointwise with the prescribed formula. -/
theorem truncatedSchwartz_apply (hp : 5 < p) (he : 0 < ε) (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    truncatedSchwartz hp he hR ht (x, v) = truncated p ε R t x v := rfl

end Boltzmann
