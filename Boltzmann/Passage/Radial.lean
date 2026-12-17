module

public import Boltzmann.Collision.Truncation
public import Boltzmann.Construction.Coefficients
public import Boltzmann.Fast.Measurability

/-!
# A uniform radial estimate for the limit

In §5 the singularity at zero relative speed is dealt with by local
integrability. At a fixed speed the change of the radial coefficient
due to dilation is of order ρ², uniformly along the regularisations.
Passing to the limit at this elementary level gives the same bound
for the power kernel, including at relative speed zero.

Section 5 (`sec:limit`). See `Passage.common_radial` and `Passage.measurable_slice`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Passage
open MeasureTheory Set Filter Topology

/-- The radial bounds used after azimuthal cancellation. -/
structure Radial (γ K : ℝ) (a : ℝ → ℝ) : Prop where
  /-- Measurability in the radius. -/
  measurable : Measurable a
  /-- Domination by the homogeneous kernel. -/
  upper : ∀ r, 0 ≤ r → |a r| ≤ r ^ γ
  /-- The Jacobian and the change of speed cost only the second angular moment. -/
  difference : ∀ r, 0 ≤ r → ∀ ρ ∈ Ioc (0 : ℝ) 1,
    |stretch ρ ^ 3 * a (r * stretch ρ) - a r| ≤ K * r ^ γ * ρ ^ 2

variable {γ K : ℝ} {a : ℝ → ℝ}

/-- The estimate survives pointwise limits of radial factors. -/
theorem Radial.limit {A : ℕ → ℝ → ℝ} (hm : Measurable a)
    (h : ∀ᶠ n in atTop, Radial γ K (A n)) (ha : ∀ r, Tendsto (fun n => A n r) atTop (𝓝 (a r))) :
    Radial γ K a where
  measurable := hm
  upper r hr := le_of_tendsto (ha r).abs (h.mono fun _ hn => hn.upper r hr)
  difference r hr ρ hρ := le_of_tendsto
    (((ha (r * stretch ρ)).const_mul (stretch ρ ^ 3)).sub (ha r)).abs
    (h.mono fun _ hn => hn.difference r hr ρ hρ)

/-- A common constant in the dilation bound for both types of radial coefficient. -/
theorem common_radial (hγ : γ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ Radial γ K (fun r => r ^ γ) ∧
      ∀ n : ℝ, 0 < n → Radial γ K (radialApprox γ n) := by
  obtain ⟨K, hK, h⟩ := exists_radialWord_difference_bound hγ 0
  have hu (n : ℝ) (hn : 0 < n) : Radial γ K (radialApprox γ n) := by
    refine ⟨by unfold radialApprox; fun_prop, ?_, ?_⟩
    · intro r hr
      rw [abs_of_nonneg (radialApprox_nonneg γ hn hr)]
      exact radialApprox_le γ hn hr
    intro r hr ρ hρ
    rw [mul_comm r (stretch ρ)]
    exact (h n r ρ hn hr ⟨hρ.1.le,hρ.2⟩).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radialApprox_le γ hn hr) hK.le) (sq_nonneg _))
  refine ⟨K,hK,Radial.limit (A := fun n => radialApprox γ n) (by fun_prop) ?_
    (tendsto_radialApprox γ),hu⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using hu n (by exact_mod_cast hn)

/-- The measurable version of the velocity-angle integrand in `eq:change`. -/
theorem measurable_slice (ha : Measurable a) {g h : Vel → ℝ} (hg : Measurable g)
    (hh : Measurable h) (v : Vel) : Measurable (carlemanSlice a g h v) := by
  have hm := Fast.measurable_azimuth_integral hh v
  unfold carlemanSlice stretch
  exact (hg.comp measurable_fst).mul (((by fun_prop : Measurable
    (fun p : Vel × ℝ => Real.sqrt (1 + p.2 ^ 2) ^ 3 * a (‖p.1 - v‖ * Real.sqrt (1 + p.2 ^ 2)))).mul hm).sub (by fun_prop))

end Boltzmann.Passage
