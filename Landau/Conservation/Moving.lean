module

public import Landau.Conservation.Physical

/-!
# Integrable moment densities in moving coordinates

Section 4.1, (2.1) (`eq:g`) and (3.2) (`eq:rhs`). The shear preserves
phase volume and the velocity variable. In these coordinates the
derivative of a weighted density only involves the collision term. Its
size on a closed time slab is controlled by the same integrable weight
as for the initial data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau

/-- Spatial measurability of the diffusion coefficients, obtained by
taking the velocity integral of a jointly measurable function. -/
theorem measurable_diffusion_entry {g : Phase → ℝ} (hg : Measurable g) (s : ℝ) (i j : Fin 3) :
    Measurable (fun q => diffusion s g q i j) := by
  have hm : Measurable (fun z : Phase × Vel =>
      K z.2 i j * g (z.1.1 - s • z.2, z.1.2 - z.2)) :=
    ((measurable_K i j).comp measurable_snd).mul (hg.comp (by fun_prop))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The moving equation has a measurable right hand side on every smooth
phase slice. -/
theorem measurable_movingRhs {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) (ε s : ℝ) :
    Measurable (movingRhs ε s g) := by
  have hd := ((hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  unfold movingRhs diffuse
  refine measurable_const.mul (Measurable.add ?_
    (measurable_const.mul (hg.continuous.measurable.pow_const _)))
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_diffusion_entry hg.continuous.measurable s i j).mul
      ((hd.clm_apply continuous_const).clm_apply continuous_const).measurable

namespace Conservation

/-- Integrable weight for the time derivative and the moment itself. -/
def energyWeight (q : Phase) : ℝ := bracket q.2 ^ 2 * P q.1 q.2

/-- The energy weight is absolutely integrable jointly in y and v. -/
theorem integrable_energyWeight : Integrable energyWeight (volume.prod volume) := by
  unfold energyWeight
  simpa only [pow_zero, mul_one] using integrable_moving_weight 0

/-- A moment density after changing variables along free transport. -/
def tested (ε : ℝ) (p : Invariant) (g : Phase → ℝ) (q : Phase) : ℝ :=
  p.test q.2 * (ε * g q)

/-- Measurability after applying a collision invariant. -/
theorem measurable_tested {g : Phase → ℝ} (hg : Measurable g) (ε : ℝ) (p : Invariant) :
    Measurable (tested ε p g) :=
  (p.continuous_test.measurable.comp measurable_snd).mul (measurable_const.mul hg)

/-- A direct bound for the tested density, also used on the collision term. -/
theorem norm_tested_le {g : Phase → ℝ} {ε A : ℝ} {q : Phase}
    (hε : 0 ≤ ε) (hg : |g q| ≤ A * P q.1 q.2) (p : Invariant) :
    ‖tested ε p g q‖ ≤ ε * A * energyWeight q := by
  rw [tested, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε]
  refine (mul_le_mul (p.abs_test_le q.2) (mul_le_mul_of_nonneg_left hg hε)
    (by positivity) (sq_nonneg _)).trans_eq ?_
  unfold energyWeight
  ring

end Conservation

namespace Controlled

open Conservation

variable {ε t T : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- A locally uniform bound for the right hand side of the moving equation. -/
theorem movingRhs_le (hT : T < 1) (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    |movingRhs ε (1 - t) (g t) q| ≤ C 0 * ε * Lambda (1 - T) * P q.1 q.2 := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT⟩
  have hi := hg.rhs (n := 0) Fin.elim0 t ht' q
  simp only [Bernstein.mixed_zero, Bernstein.wCount_empty, weight, pow_zero, mul_one] at hi
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht'.2, sub_le_self _ ht.1⟩
  have hl : Lambda (1 - t) ≤ Lambda (1 - T) :=
    Real.log_le_log (div_pos (Real.exp_pos _) hs.1)
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr hT) (sub_le_sub_left ht.2 _))
  rw [mul_right_comm _ (Lambda _)]
  exact hi.trans (mul_le_mul_of_nonneg_left ((Bernstein.rate_le_lambda hs _).trans hl)
    (mul_nonneg (mul_nonneg (hg.const_pos _).le hg.pos.le) (P_pos _ _).le))

/-- Integrability of each tested density in moving variables. -/
theorem integrable_tested (ht : t ∈ Ico (0 : ℝ) 1) (p : Invariant) :
    Integrable (tested ε p (g t)) (volume.prod volume) :=
  (integrable_energyWeight.const_mul (ε * C 0)).mono'
    (measurable_tested (hg.smooth _ ht).continuous.measurable _ _).aestronglyMeasurable
    (.of_forall fun q => norm_tested_le hg.pos.le (hg.moving_value_le ht q) p)

/-- Integrability of each tested collision term in moving variables. -/
theorem integrable_tested_rhs (ht : t ∈ Ico (0 : ℝ) 1) (p : Invariant) :
    Integrable (tested ε p (movingRhs ε (1 - t) (g t))) (volume.prod volume) :=
  (integrable_energyWeight.const_mul (ε * (C 0 * ε * Lambda (1 - t)))).mono'
    (measurable_tested (measurable_movingRhs (hg.smooth _ ht) _ _) _ _).aestronglyMeasurable
    (.of_forall fun q => norm_tested_le hg.pos.le (hg.movingRhs_le ht.2 ⟨ht.1, le_rfl⟩ q) p)

end Controlled
end Landau
