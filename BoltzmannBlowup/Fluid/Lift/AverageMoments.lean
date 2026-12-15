module

public import BoltzmannBlowup.Fluid.Lift.Moments

/-!
# Averaging the moment identities in time

In §3, `sec:inverse`, `eq:lift`, we use Fubini after the two integration
by parts cancellations. The lemmas `average_mass` and `average_current`
reduce the problem to the scalar Fourier computation in each component.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

variable (φ : 𝓢(ℝ,ℝ)) (f : Coordinates) {K : ℝ}

/-- Integrability of any continuous observable against a shell-supported slice. -/
theorem observable_integrable {A : Phase → ℝ} (hA : Continuous A)
    (hs : ∀ y z, A (y,z) ≠ 0 → K ≤ ‖z‖ ∧ ‖z‖ ≤ 3*K)
    (s : ℝ) (y : Vel) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vel → E} (hg : Continuous g) :
    Integrable (fun z => A (y + s • z,z) • g z) := by
  apply (show Continuous (fun z => A (y + s • z,z) • g z) by fun_prop)
    |>.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (3*K))
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact (hs (y + s • z) z (fun he => hz (by simp [he]))).2

private theorem integrable_pair (hK : 0 < K) (s : ℝ) (y : Vel)
    {g : Vel → ℝ} (hg : Continuous g) :
    Integrable (fun p : ℝ × Vel => φ p.1 *
      (amplitude f (y + (s - p.1) • p.2, K⁻¹ • p.2) * g p.2)) (volume.prod volume) := by
  obtain ⟨C, hC, he⟩ := (amplitude f).decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at he
  let B := closedBall (0:Vel) (3*K)
  have hi : Integrable (B.indicator (fun z => C * ‖g z‖)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((continuous_const.mul hg.norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  apply (φ.integrable.norm.mul_prod hi).mono' (by fun_prop)
  refine ae_of_all _ fun ⟨t,z⟩ => ?_
  simp only [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)
  · have hz₀ : amplitude f (y + (s - t) • z, K⁻¹ • z) = 0 := by
      by_contra hn
      have h := (amplitude_shell f _ hn).2
      simp only [norm_smul_of_nonneg (inv_nonneg.mpr hK.le), ← div_eq_inv_mul, div_le_iff₀ hK] at h
      exact hz (by simpa [B, mem_closedBall] using h)
    rw [indicator_of_notMem hz, hz₀, norm_zero, zero_mul]

/-- Interchange of the time integral with the observable. -/
theorem average_observable (hK : 0 < K) (s : ℝ) (y : Vel) {g : Vel → ℝ} (hg : Continuous g) :
    (∫ z, average φ (amplitude f) K (y + s • z,z) * g z) =
      (K⁻¹)^3 * ∫ t, φ t * ∫ z, amplitude f (y + (s - t) • z, K⁻¹ • z) * g z := by
  have h := integral_integral_swap (f := fun (t : ℝ) z => φ t *
    (amplitude f (y + (s - t) • z, K⁻¹ • z) * g z)) (integrable_pair φ f hK s y hg)
  simp_rw [integral_const_mul] at h
  rw [h]
  simp_rw [average, term, shear_apply, ← integral_const_mul, ← integral_mul_const]
  simp only [sub_smul, ← add_sub_assoc, mul_assoc]

/-- The signed lift has vanishing transported density at every time and point. -/
theorem average_mass (hf : Incompressible f) (hK : 0 < K) (s : ℝ) (y : Vel) :
    (∫ z, average φ (amplitude f) K (y + s • z,z)) = 0 := by
  have h := average_observable φ f hK s y (g := fun _ => 1) continuous_const
  simpa [amplitude_mass f hf hK] using h

/-- A coordinate of the lifted current as a scalar convolution. -/
theorem average_current (hf : Incompressible f) (hK : 1 ≤ K) (s : ℝ) (y : Vel) (i : Fin 3) :
    (∫ z : Vel, average φ (amplitude f) K (y + s • z,z) • z) i =
      (K⁻¹)^2 * ∫ t, φ t * ∫ z : Vel, cutoff (K⁻¹ • z) * f i (y + (s - t) • z) := by
  have hp := zero_lt_one.trans_le hK
  have hs := (average_smooth φ (amplitude f) hK).continuous
  have hi := observable_integrable hs
    (fun y z => average_support φ (amplitude f) (amplitude_shell f) hK (y,z)) s y continuous_id
  simp only [id_eq] at hi
  let g : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
  change g (∫ z : Vel, average φ (amplitude f) K (y + s • z,z) • z) = _
  rw [← g.integral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]
  rw [average_observable φ f hp s y g.continuous]
  change (K⁻¹)^3 * (∫ t, φ t * ∫ z, amplitude f (y + (s - t) • z, K⁻¹ • z) * z i) = _
  simp_rw [amplitude_current f hf hp _ y i, ← mul_assoc, mul_comm (φ _) K, mul_assoc K (φ _)]
  rw [integral_const_mul]
  field_simp

end BoltzmannBlowup.Fluid.Lift
