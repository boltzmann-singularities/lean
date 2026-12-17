module

public import Landau.Kernel.Control
public import Landau.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The radial majorants in three velocity dimensions

For the scalar integrals in §2 (`eq:shell`, `eq:kernel`) and §4 (`eq:Hj`),
`wide` controls the tails, `half` the low velocities with a derivative,
and `critical` the low velocities without a derivative. We account for
the logarithmic loss by an explicit primitive. The scalar calculation
for `wide` is adapted from the focusing branch of
`boltzmann-singularities/lean`, module
`BoltzmannBlowup.Characteristics.LossTail`, Apache 2.0.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau.Kernel

/-- A radial majorant with inverse-square singularity and inverse-fourth-power tail. -/
def wide (m r : ℝ) : ℝ := 1 / (r ^ 2 * max r m ^ 2)

/-- The majorant is nonnegative, also at the origin. -/
theorem wide_nonneg (m r : ℝ) : 0 ≤ wide m r :=
  div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem wide_scalar {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun r : ℝ => r ^ 2 * wide M r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r ^ 2 * wide M r) = 2 / M := by
  let F := fun r : ℝ => r ^ 2 * wide M r
  have e₁ : EqOn F (fun _ => 1 / M ^ 2) (Ioc 0 M) := by
    intro r hr
    have hp : 0 < r := hr.1
    unfold F wide
    rw [max_eq_right hr.2]
    field_simp
  have e₂ : EqOn F (fun r => r ^ (-2 : ℝ)) (Ioi M) := by
    intro r hr
    have hp : 0 < r := hM.trans hr
    change F r = r ^ (-2 : ℝ)
    unfold F wide
    rw [max_eq_left (le_of_lt hr), Real.rpow_neg hp.le, Real.rpow_ofNat]
    field_simp
  have h₁ : IntegrableOn F (Ioc 0 M) := by
    rw [integrableOn_congr_fun e₁ measurableSet_Ioc]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h₂ : IntegrableOn F (Ioi M) := by
    rw [integrableOn_congr_fun e₂ measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hM
  have hd : Disjoint (Ioc 0 M) (Ioi M) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hu : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => (le_or_gt r M).imp_left (fun hr => ⟨h,hr⟩),
      fun h => h.elim And.left hM.trans⟩
  change IntegrableOn F _ ∧ (∫ r in Ioi (0 : ℝ), F r) = _
  rw [hu, integrableOn_union, setIntegral_union hd measurableSet_Ioi h₁ h₂,
    setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioi e₂,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hM.le, sub_zero,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  exact ⟨⟨h₁,h₂⟩, by field_simp; ring⟩

/-- Integral of the two-power majorant, including the angular constant. -/
theorem wide_bound {m : ℝ} (hm : 0 < m) :
    Bound (fun u => wide m ‖u‖) (8 * π / m) := by
  obtain ⟨hi, he⟩ := wide_scalar hm
  exact (radial_bound (fun r _ => wide_nonneg m r) hi he.le).trans (by ring_nf; exact le_rfl)

/-- The inverse power produced by logarithmic comparison below the velocity scale. -/
def half (m : ℝ) : ℝ → ℝ :=
  (Iic m).indicator (fun r => 1 / (r ^ 2 * Real.sqrt r))

/-- Pointwise positivity in the weak sense for the truncated inverse power. -/
theorem half_nonneg (m r : ℝ) : 0 ≤ half m r := by
  unfold half
  exact indicator_nonneg (fun x _ => by positivity) _

/-- Integral of the low-velocity inverse power. -/
theorem half_bound {m : ℝ} (hm : 0 < m) :
    Bound (fun u => half m ‖u‖) (8 * π * Real.sqrt m) := by
  have hi : IntegrableOn (fun r => r ^ (-(1 / 2) : ℝ)) (Ioc (0 : ℝ) m) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have he : (∫ r in Ioc (0 : ℝ) m, r ^ (-(1 / 2) : ℝ)) = 2 * Real.sqrt m := by
    rw [← intervalIntegral.integral_of_le hm.le,
      integral_rpow (Or.inl (by norm_num : (-(1 / 2) : ℝ) > -1)),
      show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      Real.sqrt_eq_rpow]
    ring
  unfold half
  refine (radial_bound_cut (fun r hr => by positivity) ?_ hi he.le).trans ?_
  · intro r hr
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
    field_simp
  · exact le_of_eq (by ring)

/-- The density whose primitive controls the borderline Coulomb integral. -/
def logDensity (r : ℝ) : ℝ := 1 / ((Real.exp 1 + r) * L r ^ (3 / 4 : ℝ))

/-- Derivative of the leading primitive of the logarithmic loss. -/
theorem log_primitive_deriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun t => 4 * L t ^ (1 / 4 : ℝ)) (logDensity r) r := by
  have hl := L_pos hr
  have he : 0 < Real.exp 1 + r := by positivity
  have h : HasDerivAt L ((Real.exp 1 + r)⁻¹) r := by
    unfold L
    simpa only [one_div, L] using ((hasDerivAt_id' r).const_add (Real.exp 1)).log he.ne'
  convert (h.rpow_const (p := 1 / 4) (Or.inl hl.ne')).const_mul 4 using 1
  rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num, Real.rpow_neg hl.le, logDensity]
  field_simp

/-- Critical radial majorant truncated at m. -/
def critical (m : ℝ) : ℝ → ℝ :=
  (Iic m).indicator (fun r => logDensity r / r ^ 2)

/-- The critical majorant is nonnegative for every radius. -/
theorem critical_nonneg (m : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ critical m r := by
  unfold critical
  by_cases h : r ∈ Iic m
  · rw [indicator_of_mem h]
    have := L_pos hr
    unfold logDensity
    positivity
  · simp only [indicator_of_notMem h, le_refl]

/-- Integral of the critical low-velocity majorant. -/
theorem critical_bound {m : ℝ} (hm : 0 < m) :
    Bound (fun u => critical m ‖u‖) (16 * π * L m ^ (1 / 4 : ℝ)) := by
  have hc : ContinuousOn logDensity (Ici 0) := by
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).mul
      (L_continuousOn.rpow_const fun _ _ => Or.inr (by norm_num))) ?_
    intro r hr
    change 0 ≤ r at hr
    have := L_pos hr
    change (Real.exp 1 + r) * L r ^ (3 / 4 : ℝ) ≠ 0
    positivity
  have hi : IntervalIntegrable logDensity volume 0 m :=
    (hc.mono (by rw [uIcc_of_le hm.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have he : (∫ r in Ioc (0 : ℝ) m, logDensity r) ≤ 4 * L m ^ (1 / 4 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hm.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => 4 * L t ^ (1 / 4 : ℝ)) _ hi]
    · exact sub_le_self _ (mul_nonneg (by norm_num) (Real.rpow_nonneg (L_pos le_rfl).le _))
    · rw [uIcc_of_le hm.le]
      exact fun _ hr => log_primitive_deriv hr.1
  unfold critical
  refine (radial_bound_cut ?_ ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).mp hi) he).trans (le_of_eq (by ring))
  · intro r hr
    have := L_pos hr
    unfold logDensity
    positivity
  · intro r hr
    exact mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')

end Landau.Kernel
