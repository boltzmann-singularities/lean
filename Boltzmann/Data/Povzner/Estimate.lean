module

public import Boltzmann.Data.Povzner.Azimuth
public import Boltzmann.Angular.Regularisation

/-!
# A uniform Povzner inequality

This proves the angular estimate used for `eq:mom` (5.1) in §5, both with and
without angular regularisation. Any r of the 2n+4 powers can be assigned to the
partner at a cost depending on n and r. We will use r = 3 for spatial moments and
r = 1 for velocity moments.

The main estimates are `meanJump_nonpos`, `angularJump_nonpos` and
`angularJump_μn_le`. The sign for disparate pairs holds at every angle after
azimuthal averaging.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Filter

/-- Symmetric product with r factors assigned to the partner. -/
def splitProduct (n r : ℕ) (u v : ℝ) : ℝ :=
  u ^ (2 * n + 4 - r) * v ^ r + v ^ (2 * n + 4 - r) * u ^ r

/-- The symmetric product is invariant under exchanging the particles. -/
theorem splitProduct_comm (n r : ℕ) (u v : ℝ) :
    splitProduct n r u v = splitProduct n r v u := add_comm _ _

/-- At separated scales the averaged increment is nonpositive at every angle. -/
theorem meanJump_nonpos (n : ℕ) (x v w : Vel) (τ ρ : ℝ)
    (hgap : gapConst n * gauge x τ w ^ 2 ≤ gauge x τ v ^ 2) :
    meanJump (power n x τ) v w ρ ≤ 0 := by
  obtain ⟨ha, ha', _⟩ := fraction_bounds ρ
  have hvw : gauge x τ w ≤ gauge x τ v :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq
      ((le_mul_of_one_le_left (sq_nonneg _) (one_le_gapConst n)).trans hgap) (bracket_pos _).le)
  apply (meanJump_bounds n x v w τ ρ hvw).2.trans
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (pow_nonneg (sq_nonneg _) _))
    (sub_nonpos.mpr hgap)

/-- The positive part of the averaged increment grows at most quadratically in ρ. -/
theorem meanJump_le_power (n : ℕ) (x v w : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) :
    meanJump (power n x τ) v w ρ ≤ ρ ^ 2 * gapConst n * power n x τ v := by
  obtain ⟨ha, ha', haρ⟩ := fraction_bounds ρ
  have hh := sq_nonneg (gauge x τ v)
  have hg := zero_le_one.trans (one_le_gapConst n)
  have hkh := pow_le_pow_left₀ (bracket_pos _).le hvw 2
  have hfrac : fraction ρ * (1 - fraction ρ) ≤ ρ ^ 2 :=
    (mul_le_of_le_one_right ha (sub_le_self _ ha)).trans haρ
  apply (meanJump_bounds n x v w τ ρ hvw).2.trans
  rw [power_eq]
  have hu := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (pow_nonneg hh (n + 1))
  have hh' := (sub_le_self (gapConst n * gauge x τ w ^ 2) hh).trans
    (mul_le_mul_of_nonneg_left hkh hg)
  exact (mul_le_mul_of_nonneg_left hh' hu).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac
      (pow_nonneg hh (n + 1))) (mul_nonneg hg hh)).trans_eq (by ring))

private theorem meanJump_le_ordered (n r : ℕ) (hr : r ≤ 2 * n + 4)
    (x v w : Vel) (τ ρ : ℝ) (hvw : gauge x τ w ≤ gauge x τ v) :
    meanJump (power n x τ) v w ρ ≤
      ρ ^ 2 * (gapConst n ^ (r + 1) * splitProduct n r (gauge x τ v) (gauge x τ w)) := by
  have hv : 0 < gauge x τ v := bracket_pos _
  have hw : 0 < gauge x τ w := bracket_pos _
  have hg := zero_lt_one.trans_le (one_le_gapConst n)
  unfold splitProduct
  rcases le_total (gapConst n * gauge x τ w ^ 2) (gauge x τ v ^ 2) with hgap | hgap
  · exact (meanJump_nonpos n x v w τ ρ hgap).trans (by positivity)
  have hd : gauge x τ v ≤ gapConst n * gauge x τ w := by
    apply (le_abs_self _).trans (abs_le_of_sq_le_sq _ (mul_nonneg hg.le hw.le))
    rw [mul_pow]
    exact hgap.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_gapConst n) (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _))
  have hpow : power n x τ v ≤
      gauge x τ v ^ (2 * n + 4 - r) * (gapConst n * gauge x τ w) ^ r := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hd r)
      (pow_nonneg hv.le _))
    rw [← pow_add, Nat.sub_add_cancel hr, power]
  apply (meanJump_le_power n x v w τ ρ hvw).trans
  apply (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ρ ^ 2 * gapConst n)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (by positivity)) (sq_nonneg ρ))
  exact le_of_eq (by ring)

/-- Split estimate for the pair in either order. -/
theorem meanJump_le (n r : ℕ) (hr : r ≤ 2 * n + 4) (x v w : Vel) (τ ρ : ℝ) :
    meanJump (power n x τ) v w ρ ≤
      ρ ^ 2 * (gapConst n ^ (r + 1) * splitProduct n r (gauge x τ v) (gauge x τ w)) := by
  rcases le_total (gauge x τ w) (gauge x τ v) with h | h
  · exact meanJump_le_ordered n r hr x v w τ ρ h
  rw [meanJump_swap _ w v, splitProduct_comm]
  exact meanJump_le_ordered n r hr x w v τ ρ h

private theorem meanJump_abs_ordered (n : ℕ) (x v w : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) :
    |meanJump (power n x τ) v w ρ| ≤
      ρ ^ 2 * (((n : ℝ) + 2 + gapConst n) * (power n x τ v + power n x τ w)) := by
  have hg := zero_le_one.trans (one_le_gapConst n)
  have hv : 0 ≤ power n x τ v := pow_nonneg (bracket_pos _).le _
  have hw : 0 ≤ power n x τ w := pow_nonneg (bracket_pos _).le _
  refine abs_le.mpr ⟨le_trans ?_ (meanJump_bounds n x v w τ ρ hvw).1,
    le_trans (meanJump_le_power n x v w τ ρ hvw) ?_⟩
  · rw [neg_le_neg_iff, ← power_eq]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (fraction_bounds ρ).2.2 (by positivity : 0 ≤ (n : ℝ) + 2)) hv).trans
    rw [mul_comm ((n : ℝ) + 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right hg)
      (le_add_of_nonneg_right hw) hv (by positivity)) (sq_nonneg _)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right hw) hv (by positivity)) (sq_nonneg _)

/-- Absolute quadratic bound, requiring no angular truncation. -/
theorem meanJump_abs (n : ℕ) (x v w : Vel) (τ ρ : ℝ) :
    |meanJump (power n x τ) v w ρ| ≤
      ρ ^ 2 * (((n : ℝ) + 2 + gapConst n) * (power n x τ v + power n x τ w)) := by
  rcases le_total (gauge x τ w) (gauge x τ v) with h | h
  · exact meanJump_abs_ordered n x v w τ ρ h
  rw [meanJump_swap _ w v, add_comm (power n x τ v)]
  exact meanJump_abs_ordered n x w v τ ρ h

/-- Integrability of the averaged pair jump uses just the second angular moment. -/
theorem integrable_meanJump (n : ℕ) (x v w : Vel) (τ : ℝ)
    {μ : Measure ℝ} (hμ : Integrable (fun ρ : ℝ => ρ ^ 2) μ) :
    Integrable (meanJump (power n x τ) v w) μ := by
  refine (hμ.mul_const (((n : ℝ) + 2 + gapConst n) *
    (power n x τ v + power n x τ w))).mono'
      (measurable_meanJump (continuous_power n x τ) v w).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ρ => by rw [Real.norm_eq_abs]; exact meanJump_abs _ _ _ _ _ _

/-- Povzner sign for arbitrary angular laws supported in the half-angle parameter. -/
theorem angularJump_nonpos (n : ℕ) (x v w : Vel) (τ : ℝ) (μ : Measure ℝ)
    (hgap : gapConst n * gauge x τ w ^ 2 ≤ gauge x τ v ^ 2) :
    angularJump μ (power n x τ) v w ≤ 0 :=
  integral_nonpos fun ρ => meanJump_nonpos n x v w τ ρ hgap

/-- An explicit angular constant, uniform in the approximation index. -/
def angularConst (n r : ℕ) (μ : Measure ℝ) : ℝ :=
  (∫ ρ, ρ ^ 2 ∂μ) * gapConst n ^ (r + 1)

/-- Nonnegativity of the explicit constant. -/
theorem angularConst_nonneg (n r : ℕ) (μ : Measure ℝ) : 0 ≤ angularConst n r μ :=
  mul_nonneg (integral_nonneg sq_nonneg)
    (pow_nonneg (zero_le_one.trans (one_le_gapConst n)) _)

/-- Uniform Povzner bound for any dominated angular measure, with the
constant depending only on the unregularised angular second moment. -/
theorem angularJump_le (n r : ℕ) (hr : r ≤ 2 * n + 4) (x v w : Vel) (τ : ℝ)
    {μ ν : Measure ℝ} (hμ : Integrable (fun ρ : ℝ => ρ ^ 2) μ) (hν : ν ≤ μ) :
    angularJump ν (power n x τ) v w ≤
      angularConst n r μ * splitProduct n r (gauge x τ v) (gauge x τ w) := by
  have hg := zero_le_one.trans (one_le_gapConst n)
  have hv : 0 ≤ gauge x τ v := (bracket_pos _).le
  have hw : 0 ≤ gauge x τ w := (bracket_pos _).le
  have hν' := hμ.mono_measure hν
  change (∫ ρ, meanJump (power n x τ) v w ρ ∂ν) ≤ _
  apply (integral_mono (integrable_meanJump n x v w τ hν') (hν'.mul_const _)
    (meanJump_le n r hr x v w τ)).trans
  rw [integral_mul_const, angularConst, mul_assoc]
  unfold splitProduct
  exact mul_le_mul_of_nonneg_right
    (integral_mono_measure hν (Eventually.of_forall sq_nonneg) hμ) (by positivity)

/-- Application to the regularisations in §4. -/
theorem angularJump_μn_le {s : ℝ} {N : Bool} (L : AngularLaw s N) (j n r : ℕ)
    (hr : r ≤ 2 * n + 4) (x v w : Vel) (τ : ℝ) :
    angularJump (L.μn j) (power n x τ) v w ≤
      angularConst n r L.μ * splitProduct n r (gauge x τ v) (gauge x τ w) :=
  angularJump_le n r hr x v w τ L.integrable_sq (L.μn_le j)

end Boltzmann.Povzner
