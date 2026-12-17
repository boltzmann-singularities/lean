module

public import BoltzmannSoft.Characteristics.Affine
public import BoltzmannSoft.Characteristics.Scales
public import BoltzmannSoft.Plane.Characteristics.Shell
public import BoltzmannSoft.Plane.Characteristics.Line

/-!
# Intermediate estimates along planar characteristics

This specialises §2.1 (`sec:line`) to Remark 4 (Dimension two).
The results here accompany the direct proof
of `eq:line` (2.1) by radial integration. Theorems `gaussian_line_min`
and `small_speed_profiles` treat the near-diagonal region. Theorem
`shell_density` gives the exact law used for `eq:shift` (2.3), and
`dyadic_profile_bound` sums the profile from `eq:shell` (2.2).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric Function

namespace BoltzmannSoft.Plane.LineEstimate

/-- The minimum of the time and projection bounds before reducing to a power. -/
theorem gaussian_line_min {T : ℝ} (hT : 0 ≤ T) (Y u : Vel) (hu : u ≠ 0) :
    (∫ s in Icc 0 T, Real.exp (-‖Y + (1 - s) • u‖ ^ 2)) ≤
      min T (Real.sqrt Real.pi / ‖u‖) :=
  le_min (Scales.gaussian_time_le hT (fun s => ‖Y + (1 - s) • u‖))
    (gaussian_line_bound_on T Y u hu)

/-- All four brackets are comparable at relative speeds at most one. -/
theorem small_speed_brackets (v w : Vel) (σ : Dir) (hr : ‖v - w‖ ≤ 1) :
    ∀ y ∈ ({v, w, postV v w σ.val, postW v w σ.val} : Set Vel),
      bracket v / 2 ≤ bracket y ∧ bracket y ≤ 2 * bracket v := by
  have hσ : ‖σ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  apply Scales.bracket_comparison one_le_bracket bracket_triangle _ hr
  simpa [sub_eq_add_neg] using shifted_energy v v w σ.val (-1) hσ

/-- At small relative speeds both profile factors in the normalised
collision integral are controlled by B(V). -/
theorem small_speed_profiles (k : Kernel) (v w : Vel) (σ : Dir) (hr : ‖v - w‖ ≤ 1) :
    profile k w ≤ 16 * profile k v ∧
    profile k (postV v w σ.val) * profile k (postW v w σ.val) / profile k v ≤
      256 * profile k v := by
  have h (y : Vel) (hy : y ∈ ({v, w, postV v w σ.val, postW v w σ.val} : Set Vel)) :
      profile k y ≤ 16 * profile k v := by
    have hb := (small_speed_brackets v w σ hr y hy).1
    simpa only [div_self (bracket_pos v).ne', Real.one_rpow, mul_one] using
      larger_factor k (v := v) (y := y) le_rfl (by linarith only [hb])
  have hv := profile_pos k v
  refine ⟨h w (by simp), (div_le_iff₀ hv).mpr ?_⟩
  exact (mul_le_mul (h _ (by simp)) (h _ (by simp)) (profile_pos _ _).le
    (by positivity)).trans_eq (by ring)

/-- The translated uniform shell law and its support and density bounds.
The parameter c is the manuscript's λ and may be any positive number. -/
theorem shell_density (v : Vel) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    let A := 3 * Real.pi
    let ρ := Scales.shellDensity v (c * R) A
    (∀ F : Vel → ℝ, shellMean R (fun u => F (v - c • u)) = ∫ y, ρ y * F y) ∧
    (∀ y, ρ y ≤ A⁻¹ * ((c * R) ^ 2)⁻¹) ∧
    (bracket v ≤ 4 * (c * R) → support ρ ⊆ ball (0 : Vel) (6 * (c * R))) := by
  intro A ρ
  have hd : Module.finrank ℝ Vel = 2 := by simp [Vel]
  have ha : 0 < A := by unfold A; positivity
  have hS := mul_pos hc hR
  refine ⟨Scales.shellDensity_formula volume v hc ?_, fun y => ?_, fun h =>
    Scales.shellDensity_support A ((norm_le_bracket v).trans h)⟩
  · rw [hd]
    exact shell_volume hR
  · simpa only [hd] using Scales.shellDensity_le v y hS ha

/-- The dyadic sum of B(V+R) after multiplying by R^(p−1). -/
theorem dyadic_profile_bound (k : Kernel) (v : Vel) {κ : ℝ} (hu : κ < min 1 (degree k)) :
    Summable (Scales.dyadicTerm (scalarProfile k) (degree k) (bracket v)) ∧
    (∑' j, Scales.dyadicTerm (scalarProfile k) (degree k) (bracket v) j) ≤
      ((1 - 2 ^ (κ - 1))⁻¹ + 2) * bracket v ^ (-κ) :=
  Scales.dyadic_profile (degree_pos k) (one_le_bracket v) hu

end BoltzmannSoft.Plane.LineEstimate
