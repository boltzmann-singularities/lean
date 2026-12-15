module

public import BoltzmannBlowup.Fluid.Parabolic.Energy
public import BoltzmannBlowup.Fluid.Parabolic.Uniform
public import BoltzmannBlowup.Fluid.Expansion.Gaussian
public import BoltzmannBlowup.Fluid.Regular.Background
public import BoltzmannBlowup.Fluid.Moments.Algebra

/-!
# Removing parabolic rescaling from the initial preparation

The weighted phase-space approximation in `th:main` is stated for the
original velocity. The preparation constructed in `sec:regular` uses
the smooth comparison field. Here we estimate the change in that term
by an integrable product of an initial velocity envelope and a weighted
Gaussian, and pass to the diagonal limit of `sec:conclude`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Parabolic

variable {T : ℝ} {u : Field}

/-- Difference of the rescaled and original first-order Maxwellian corrections. -/
def discrepancy (u : Field) (n : ℕ) (x v : Vel) : ℝ :=
  M v * ⟪v, rescaled u n 0 x⟫ - M v * ⟪v, u 0 x⟫

private theorem discrepancy_measurable (hT : 0 < T) (h : NS T u) (n : ℕ) :
    Measurable (Function.uncurry (discrepancy u n)) := by
  have hi := (initial hT h).1
  apply Continuous.measurable
  unfold Function.uncurry
  simp only [discrepancy, rescaled_zero]
  have hm := continuous_M
  fun_prop

private theorem discrepancy_majorant (hT : 0 < T) (h : NS T u) :
    ∃ G : Phase → ℝ, Integrable G (volume.prod volume) ∧
      ∀ n z, ‖phaseWeight 2 (discrepancy u n) z‖ ≤ G z := by
  obtain ⟨g, hg, hG⟩ := initial_bound hT h 1
  refine ⟨_, (memLp_one_iff_integrable.mp hg).mul_prod
    ((integrable_norm_pow_mul_M 1).add (integrable_norm_pow_mul_M 3)), fun n z => ?_⟩
  rw [Real.norm_of_nonneg (Moments.phaseWeight_nonneg _ _ _), phaseWeight,
    Real.rpow_two, bracket_sq, discrepancy, ← mul_sub, ← inner_sub_right, abs_mul,
    abs_of_pos (M_pos _)]
  have hm := M_pos z.2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hG n z.1) (norm_nonneg z.2))) hm.le)
        (by positivity : 0 ≤ 1 + ‖z.2‖ ^ 2)).trans ?_
  simp only [Pi.add_apply]
  exact le_of_eq (by ring)

/-- Finiteness of the weighted first-order correction error for each rescaling. -/
theorem discrepancy_integrable (hT : 0 < T) (h : NS T u) (n : ℕ) :
    Integrable (phaseWeight 2 (discrepancy u n)) (volume.prod volume) := by
  obtain ⟨_, hg, hG⟩ := discrepancy_majorant hT h
  exact hg.mono' (Moments.phaseWeight_meas _ (discrepancy_measurable hT h n)).aestronglyMeasurable
    (.of_forall (hG n))

/-- The change of the first-order correction tends to zero in the weighted phase norm. -/
theorem discrepancy_limit (hT : 0 < T) (h : NS T u) :
    Tendsto (fun n => phaseNorm 2 (discrepancy u n)) atTop (𝓝 0) := by
  obtain ⟨G, hg, hG⟩ := discrepancy_majorant hT h
  conv_rhs => rw [← integral_zero Phase ℝ (μ := volume.prod volume)]
  refine tendsto_integral_of_dominated_convergence (F := fun n => phaseWeight 2 (discrepancy u n))
    G (fun n => (discrepancy_integrable hT h n).aestronglyMeasurable) hg
    (fun n => .of_forall (hG n)) (.of_forall fun z => ?_)
  have hlim := (tendsto_const_nhds (x := z.2)).inner (𝕜 := ℝ) (initial_limit hT h z.1)
  simpa only [phaseWeight, discrepancy, sub_self, abs_zero, mul_zero] using
    (((hlim.const_mul (M z.2)).sub_const (M z.2 * ⟪z.2, u 0 z.1⟫)).abs.const_mul
      (bracket z.2 ^ (2 : ℝ)))

/-- The change of the linear preparation as a measurable phase estimate. -/
theorem discrepancy_bound (hT : 0 < T) (h : NS T u) (n : ℕ) :
    Moments.Bound 2 (discrepancy u n) (phaseNorm 2 (discrepancy u n)) :=
  ⟨discrepancy_measurable hT h n, discrepancy_integrable hT h n, le_rfl⟩

/-- Transfer a preparation estimate from the smooth comparison field to the actual data. -/
theorem preparation_of_bound (hT : 0 < T) (h : NS T u) {ε : ℝ} {n : ℕ} {F : Gas} {C : ℝ}
    (hi : Moments.Bound 2 (Regular.initialError ε (rescaled u n) F) C) :
    Moments.Bound 2 (Regular.initialError ε u F) (C + phaseNorm 2 (discrepancy u n)) := by
  have he : Regular.initialError ε u F =
      Regular.initialError ε (rescaled u n) F + discrepancy u n := by
    funext x v
    simp only [Regular.initialError, discrepancy, Pi.add_apply]
    ring
  rw [he]
  exact hi.add (discrepancy_bound hT h n)

/-- The weighted preparation triangle inequality, including integrability of the result. -/
theorem preparation (hT : 0 < T) (h : NS T u) {ε : ℝ} {n : ℕ} {F : Gas}
    (hF : Continuous (Function.uncurry (F 0)))
    (hi : Integrable (phaseWeight 2 (Regular.initialError ε (rescaled u n) F)) (volume.prod volume)) :
    Integrable (phaseWeight 2 (Regular.initialError ε u F)) (volume.prod volume) ∧
      phaseNorm 2 (Regular.initialError ε u F) ≤
        phaseNorm 2 (Regular.initialError ε (rescaled u n) F) + phaseNorm 2 (discrepancy u n) := by
  have hm : Measurable (Function.uncurry (Regular.initialError ε (rescaled u n) F)) := by
    have hc := (initial hT h).1
    have hm := continuous_M
    apply Continuous.measurable
    unfold Function.uncurry at hF ⊢
    simp only [Regular.initialError, rescaled_zero]
    fun_prop
  have H := preparation_of_bound hT h (n := n) (ε := ε) (F := F) ⟨hm, hi, le_rfl⟩
  exact ⟨H.integrable, H.le⟩

end BoltzmannBlowup.Fluid.Parabolic
