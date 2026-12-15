module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Spatial

/-!
# Entropy preparation with the exact Maxwellian

The error in `sec:conclude` after division by ε² is bounded by a
constant times a² + ε|a|. The bound is uniform in the parameters
of the local Maxwellians from `sec:regular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

variable {S ε a : ℝ} {U : Field} {p : ℝ → Vel → ℝ} {u : Vel → Vel} {ψ : Vel → ℝ}

/-- Continuity of the initial fluid velocity, in the vector norm. -/
theorem initial_velocity_continuous (hS : 0 < S) (hu : HydroSolution S U p) :
    Continuous (U 0) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => ((hu.velocity i).smooth 0 ⟨le_rfl,hS.le⟩).continuous)

private theorem energy_integrable (hu : Continuous u) (hk : HasCompactSupport u) :
    Integrable (fun x => ‖u x‖^2) := by
  simp only [sq]
  exact (hu.norm.mul hu.norm).integrable_of_hasCompactSupport hk.norm.mul_right

/-- The weight in the entropy estimate is integrable independently of both
small parameters. -/
theorem entropyWeight_integrable (hu : Continuous u) (hp : Seed ψ) :
    Integrable (fun x => entropyWeight (u x) (ψ x)) := by
  have hc := hp.smooth.continuous
  have hi : Integrable (fun x => ψ x ^ 2) := by
    simp only [sq]
    exact (hc.mul hc).integrable_of_hasCompactSupport hp.compact.mul_right
  have hj : Integrable (fun x => |ψ x| * ‖u x‖^2) :=
    (hc.abs.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport hp.compact.abs.mul_right
  exact (hi.const_mul 6).add (hj.div_const 2)

/-- Exact spatial estimate before choosing a positive constant. -/
theorem initial_entropy_bound (hu : Continuous u) (hk : HasCompactSupport u)
    (hp : Seed ψ) (he : 0 < ε) (hs : ∀ x, |ε * (a * ψ x)| ≤ 1/2) :
    |(ε^2)⁻¹ * entropy (initial ε u ψ a) - (∫ x, ‖u x‖^2) / 2| ≤
      (a^2 + ε * |a|) * ∫ x, entropyWeight (u x) (ψ x) := by
  have hi := (initialDensityEntropy_integrable hu hk hp hs).const_mul ((ε^2)⁻¹)
  have hj := (energy_integrable hu hk).div_const 2
  have hl := (entropyWeight_integrable hu hp).const_mul (a^2 + ε * |a|)
  rw [(initial_entropy_integral hu hk hp hs).2,← integral_const_mul,← integral_div,
    ← integral_sub hi hj,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hl
      (.of_forall fun x => entropyDensity_scaled he (hs x) (u x)))

/-- The scaled relative entropy of the exact prepared Maxwellian equals
the initial kinetic energy up to a uniform error of order a² + ε|a|. -/
theorem maxwell_entropy (hS : 0 < S) (hu : HydroSolution S U p) (hp : Seed ψ) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ Regular.parameters ε,
      Integrable (fun z : Phase => entropyTerm z.2 (initial ε (U 0) ψ a z.1 z.2))
        (volume.prod volume) ∧
      |(ε^2)⁻¹ * entropy (initial ε (U 0) ψ a) - (∫ x, ‖U 0 x‖^2) / 2| ≤
        C * (a^2 + ε * |a|) := by
  have hc := initial_velocity_continuous hS hu
  let C := ∫ x, entropyWeight (U 0 x) (ψ x)
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,hp.small_shift] with ε he h
  have he' : 0 < ε := he
  intro a ha
  refine ⟨(initial_entropy_integral hc hu.compact hp (h a ha)).1,
    (initial_entropy_bound hc hu.compact hp he' (h a ha)).trans ?_⟩
  rw [mul_comm (max 1 C)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end BoltzmannBlowup.Fluid.Thermal
