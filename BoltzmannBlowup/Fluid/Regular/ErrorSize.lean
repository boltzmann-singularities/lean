module

public import BoltzmannBlowup.Fluid.Regular.Comparison

/-!
# The amplitude and the leading error

The adjustable thermal error in `eq:approx` is chosen after the leading
energy bound, but before the size of the correctors is known. For every
fixed corrector bound, sufficiently small Knudsen numbers then give a
moment error no larger than half the signed thermal shift at the ends of
the preparation interval.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.Regular

/-- The comparison can be applied and its error is small enough to
preserve the endpoint signs. -/
def Accurate (C K V η ε : ℝ) : Prop :=
  Admissible C V η ε ∧ ∀ a ∈ parameters ε,
    K * Real.sqrt (leadingError C V η ε a) ≤ Real.sqrt ε / 2

/-- Size of a parameter in the preparation interval. -/
theorem parameter_abs {ε a : ℝ} (ha : a ∈ parameters ε) : |a| ≤ Real.sqrt ε :=
  abs_le.mpr ha

/-- Squared size of the temperature parameter. -/
theorem parameter_sq {ε a : ℝ} (hε : 0 < ε) (ha : a ∈ parameters ε) : a^2 ≤ ε := by
  rw [← sq_abs,← Real.sq_sqrt hε.le]
  exact pow_le_pow_left₀ (abs_nonneg _) (parameter_abs ha) _

/-- Both ends belong to the allowed range. -/
theorem parameter_ends (ε : ℝ) :
    -Real.sqrt ε ∈ parameters ε ∧ Real.sqrt ε ∈ parameters ε :=
  ⟨⟨le_rfl,neg_le_self (Real.sqrt_nonneg _)⟩,⟨neg_le_self (Real.sqrt_nonneg _),le_rfl⟩⟩

private theorem error_bound {C V η ε : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hε : 0 < ε) (hm : (C * (3*V+V^2)+V)*ε ≤ C*η)
    {a : ℝ} (ha : a ∈ parameters ε) :
    comparisonError C V η ε a + V*ε^2 ≤ 2*C*η*ε := by
  calc
    _ = (C * (3*V+V^2)+V)*ε*ε + C*η*a^2 := by unfold comparisonError; ring
    _ ≤ C*η*ε + C*η*ε := add_le_add (mul_le_mul_of_nonneg_right hm hε.le)
      (mul_le_mul_of_nonneg_left (parameter_sq hε ha) (by positivity))
    _ = _ := by ring

/-- Choosing the thermal coefficient before fixing the corrector bound. -/
theorem eventually_accurate {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ ∀ V : ℝ, 0 ≤ V →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), Accurate C K V η ε := by
  let η := (16*K^2*C)⁻¹
  have hη : 0 < η := by unfold η; positivity
  have ht (c : ℝ) : Tendsto (fun ε : ℝ => c*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).const_mul c
  refine ⟨η,hη,fun V hV => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (ht (C * (3*V+V^2)+V)).eventually_lt_const (mul_pos hC hη),
    (ht (2*C*η)).eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with ε hε hm hb
  have he : 0 < ε := hε
  constructor
  · intro a ha
    exact (le_add_of_nonneg_right (mul_nonneg hV (sq_nonneg _))).trans
      ((error_bound hC hη he hm.le ha).trans hb.le)
  intro a ha
  have h₀ := error_bound hC hη he hm.le ha
  have h₁ : 0 ≤ leadingError C V η ε a := by
    unfold leadingError comparisonError
    positivity
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt h₁,div_pow,
    Real.sq_sqrt he.le,leadingError]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg K)).trans_eq ?_
  unfold η
  field_simp
  ring

/-- Uniform smallness of the moment bounds on the entire preparation range. -/
theorem eventually_moments_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * Real.sqrt ε / 2 + ε * Real.sqrt ε ≤ δ ∧
      Real.sqrt ε / 2 ≤ δ := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun ε => ε * Real.sqrt ε / 2 + ε * Real.sqrt ε)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ((ht.mul ht.sqrt).div_const 2).add (ht.mul ht.sqrt)
  have h₂ : Tendsto (fun ε => Real.sqrt ε / 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ht.sqrt.div_const 2
  exact (h₁.eventually_lt_const hδ).and (h₂.eventually_lt_const hδ) |>.mono
    fun _ h => ⟨h.1.le,h.2.le⟩

end BoltzmannBlowup.Fluid.Regular
