module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Weight

/-!
# Weighted first variation of the exact data

The weighted L¹ estimate in `sec:conclude` follows from the initial
square bound in `sec:regular`. The two independent errors in the
preparation are of order ε and |a|.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Energy WeightedInitial

variable {S D ε a B : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

private theorem initial_square (hu : Continuous (U 0)) (hp : Seed (θ 0))
    (he : 0 < ε) (hD : 0 ≤ D)
    (ht : SquareBound (volume.prod volume) (thermal (θ 0)) B)
    (hi : SmallInitial (D * ε^2) (datum ε (U 0) (θ 0) a) (leading U θ a 0)) :
    SquareBound (volume.prod volume) (difference ε (U 0) (θ 0) a)
      (2 * (D+B) * (ε+|a|)^2) := by
  let g (z : Phase) := datum ε (U 0) (θ 0) a z.1 z.2 - leading U θ a 0 z.1 z.2
  have hm : Measurable g := by
    have hm := initial_measurable hu hp.smooth.continuous ε a
    have heq := continuous_M.measurable
    have hs := continuous_sqrtM.measurable
    have hc := hp.smooth.continuous
    change Measurable (fun z : Phase => initial ε (U 0) (θ 0) a z.1 z.2) at hm
    unfold g datum leading Expansion.lead Expansion.C
    fun_prop
  obtain ⟨hj,hk⟩ := hi [] (by simp)
  have hg : SquareBound (volume.prod volume) g (D * ε^2) := ⟨hm,hj,hk⟩
  have h₁ : difference ε (U 0) (θ 0) a = fun z => g z + a * thermal (θ 0) z := by
    funext z
    unfold g difference thermal leading Expansion.lead
    ring
  rw [h₁]
  refine (hg.add (ht.scale a)).widen ?_
  have hε := pow_le_pow_left₀ he.le (le_add_of_nonneg_right (abs_nonneg a)) 2
  have ha := pow_le_pow_left₀ (abs_nonneg a) (le_add_of_nonneg_left he.le) 2
  rw [sq_abs] at ha
  linarith only [mul_le_mul_of_nonneg_left hε hD,mul_le_mul_of_nonneg_left ha ht.nonneg]

private theorem initial_test {f g : Phase → ℝ} {A r : ℝ}
    (hf : SquareBound (volume.prod volume) f A)
    (hg : SquareBound (volume.prod volume) g (B * r^2)) (hr : 0 < r) :
    (∫ z, ‖f z * g z‖ ∂volume.prod volume) ≤ (A+B)*r := by
  have h := (hf.scale r).integral_norm_mul hg
  simp only [mul_assoc r,norm_mul r,Real.norm_of_nonneg hr.le,integral_const_mul] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hr

/-- Uniform control of the weighted initial error for the exact data.
The leading-mode estimate uses only the order-zero part of the
initial square bound, and accepts any scalar parameter. -/
theorem maxwell_preparation (hS : 0 < S) (hu : HydroSolution S U p)
    (hp : Seed (θ 0)) (hD : 0 ≤ D) :
    ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ a : ℝ,
      SmallInitial (D*ε^2) (datum ε (U 0) (θ 0) a) (leading U θ a 0) →
      let E := Regular.initialError ε U (fun _ => initial ε (U 0) (θ 0) a)
      Integrable (phaseWeight 2 E) (volume.prod volume) ∧
        phaseNorm 2 E ≤ C * (ε+|a|) := by
  obtain ⟨A,hx⟩ := test_bound hu.compact hp
  obtain ⟨B,ht⟩ := thermal_bound hp
  refine ⟨max 1 (A+2*(D+B)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε he a hi E
  have hc := initial_velocity_continuous hS hu
  have hg := initial_square hc hp he hD ht hi
  have heq : phaseWeight 2 E =
      fun z => ‖test (U 0) (θ 0) z * difference ε (U 0) (θ 0) a z‖ :=
    funext (phase_eq he U (θ 0) a)
  change Integrable (phaseWeight 2 E) _ ∧ (∫ z, phaseWeight 2 E z ∂volume.prod volume) ≤ _
  rw [heq]
  exact ⟨(hx.mul hg).norm,(initial_test hx hg (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end BoltzmannBlowup.Fluid.Thermal
