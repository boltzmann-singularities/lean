module

public import BoltzmannSoft.Angular.Normalisation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An angular average vanishing at high relative speed

Section 2.5, `eq:gain` (2.9). The factor `cap` bounds the slower outgoing profile
by a power of 1 + r²(1−|μ|). This varying bound implements the shrinking cap
argument in one step. Dominated convergence against the fixed integrable density b
gives `mean_tendsto_zero`. Its convergence threshold may depend on b.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannSoft.AngularGain

/-- Decay factor which stays bounded at the two poles. -/
def cap (k : Kernel) (r μ : ℝ) : ℝ :=
  (1 + max 0 (1 - |μ|) * r ^ 2) ^ (-(degree k / 2))

/-- Nonnegativity of the angular majorant. -/
theorem cap_nonneg (k : Kernel) (r μ : ℝ) : 0 ≤ cap k r μ := by
  unfold cap
  positivity

/-- The angular majorant is bounded uniformly in the relative speed. -/
theorem cap_le_one (k : Kernel) (r μ : ℝ) : cap k r μ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (sq_nonneg _)))
    (neg_nonpos.mpr (half_pos (degree_pos k)).le)

/-- Decay at every interior cosine. -/
theorem cap_tendsto_zero (k : Kernel) {μ : ℝ} (hμ : μ ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun r => cap k r μ) atTop (𝓝 0) := by
  have h : 0 < max 0 (1 - |μ|) :=
    lt_max_of_lt_right (sub_pos.mpr (abs_lt.mpr hμ))
  have h₁ : Tendsto (fun r : ℝ => max 0 (1 - |μ|) * r ^ 2) atTop atTop :=
    tendsto_const_mul_pow_atTop (by decide) h
  exact (tendsto_rpow_neg_atTop (half_pos (degree_pos k))).comp
    (tendsto_atTop_add_const_left _ (1 : ℝ) h₁)

/-- The average of the angular majorant against the even part of b. -/
def mean (k : Kernel) (r : ℝ) : ℝ :=
  1 / 2 * ∫ μ in Icc (-1 : ℝ) 1, k.b μ * cap k r μ

private theorem cap_measurable (k : Kernel) (r : ℝ) :
    Measurable (fun μ => k.b μ * cap k r μ) := by
  refine k.b_measurable.mul ?_
  unfold cap
  fun_prop

private theorem cap_dom (k : Kernel) (r μ : ℝ) : ‖k.b μ * cap k r μ‖ ≤ k.b μ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (k.b_nonneg μ) (cap_nonneg k r μ))]
  exact mul_le_of_le_one_right (k.b_nonneg μ) (cap_le_one k r μ)

/-- The mean is nonnegative. -/
theorem mean_nonneg (k : Kernel) (r : ℝ) : 0 ≤ mean k r :=
  mul_nonneg (by norm_num) (integral_nonneg fun μ => mul_nonneg (k.b_nonneg μ) (cap_nonneg _ _ _))

/-- The mean is at most one by normalisation of b. -/
theorem mean_le_one (k : Kernel) (r : ℝ) : mean k r ≤ 1 := by
  have h := norm_integral_le_of_norm_le k.b_integrable (ae_of_all _ (cap_dom k r))
  rw [Real.norm_eq_abs, k.b_integral] at h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by norm_num)

/-- The angular average vanishes for each fixed integrable b. -/
theorem mean_tendsto_zero (k : Kernel) : Tendsto (mean k) atTop (𝓝 0) := by
  have hμ : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), μ ∈ Ioo (-1) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun r μ : ℝ => k.b μ * cap k r μ) (f := fun _ => 0) k.b
    (Eventually.of_forall fun r => (cap_measurable k r).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ (cap_dom k r)) k.b_integrable
    (hμ.mono fun μ hμ' => by simpa only [mul_zero] using
      (cap_tendsto_zero k hμ').const_mul (k.b μ))
  unfold mean
  simpa only [integral_zero, mul_zero] using h.const_mul (1 / 2 : ℝ)

/-- The scattering cosine at a relative velocity and a unit direction. -/
def cosine (u : Vel) (σ : Dir) : ℝ := ⟪‖u‖⁻¹ • u, σ.val⟫

/-- Density giving the mean after angular integration. -/
def weightedCap (k : Kernel) (u : Vel) (σ : Dir) : ℝ :=
  angularWeight k u σ * cap k ‖u‖ (cosine u σ)

/-- The weighted majorant is integrable for each incoming pair. -/
theorem weightedCap_integrable (k : Kernel) (u : Vel) :
    Integrable (weightedCap k u) scattering := by
  have hm : Measurable (weightedCap k u) :=
    (cap_measurable k ‖u‖).comp (show Measurable (cosine u) by unfold cosine; fun_prop)
  exact (angularWeight_integrable k u).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun σ => cap_dom k ‖u‖ (cosine u σ))

/-- The integrated majorant depends only on the relative speed. -/
theorem integral_weightedCap (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫ σ, weightedCap k u σ ∂scattering) = mean k ‖u‖ :=
  integral_scattering_inner (relative_direction_norm hu) (cap_measurable k ‖u‖)
    (fun μ => mul_nonneg (k.b_nonneg μ) (cap_nonneg k _ μ))

end BoltzmannSoft.AngularGain
