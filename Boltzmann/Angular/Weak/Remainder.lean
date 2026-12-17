module

public import Boltzmann.Angular.Taylor
public import Boltzmann.Data.Povzner.Azimuth

/-!
# Averaged Taylor estimate for spacetime test functions

Section 5, Compactness and conservation. The outgoing velocity differs
from the incoming one by a drift of order ρ² and a transverse displacement
of order ρ. We subtract the latter's linear term before taking the mean.
The quadratic bound here suffices at every relative speed, since p > 5
and time integration yields a full extra inverse power of the speed.

Section 5 (`sec:limit`). See `Symmetric.integral_linearJump` and
`Symmetric.Bounds.meanJump_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Povzner

/-- The test space for the full transport equation. -/
abbrev Test := ℝ × Vel × Vel → ℝ

/-- Uniform C² bounds on a spacetime test. -/
structure Bounds (φ : Test) (M : ℝ) : Prop where
  /-- The coefficient is nonnegative. -/
  nonneg : 0 ≤ M
  /-- Smoothness through order two suffices in the Taylor step. -/
  smooth : ContDiff ℝ 2 φ
  /-- Size of the observable. -/
  value : ∀ z, |φ z| ≤ M
  /-- Size of the first differential. -/
  gradient : ∀ z, ‖fderiv ℝ φ z‖ ≤ M
  /-- Size of the second differential. -/
  hessian : ∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M

variable {φ : Test} {M ρ : ℝ}

open scoped ContDiff in
/-- Every smooth compactly supported test has uniform C² bounds. -/
theorem exists_bounds (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ M : ℝ, Bounds φ M := by
  obtain ⟨M, hM, h⟩ := hs.exists_bound_iteratedFDeriv hc 2
  refine ⟨M, hM, hc.of_le (by simp), fun z => ?_, fun z => ?_, h 2 le_rfl⟩
  · simpa using h 0 (by norm_num) z
  · simpa only [norm_iteratedFDeriv_one] using h 1 (by norm_num) z

/-- A displacement in the velocity slot. -/
def shift (a : Vel) : ℝ × Vel × Vel := (0, 0, a)

/-- The product norm gives the exact size of a vertical displacement. -/
theorem norm_shift (a : Vel) : ‖shift a‖ = ‖a‖ := by
  simp [shift, Prod.norm_def, norm_nonneg]

/-- The small deterministic part of the outgoing displacement. -/
def drift (v w : Vel) (ρ : ℝ) : Vel := fraction ρ • (w - v)

/-- The oscillatory part has zero azimuthal average. -/
def transverse (v w : Vel) (ρ : ℝ) (ω : Vel) : Vel := amplitude 1 ρ v w • ω

/-- Algebraic form of the half-angle scattering velocities, including v = w. -/
theorem post_velocities (v w ω : Vel) (ρ : ℝ) :
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    postV v w σ = v + (drift v w ρ + transverse v w ρ ω) ∧
    postW v w σ = w + (drift w v ρ + -transverse v w ρ ω) := by
  have hc : (1 - ρ ^ 2) / (1 + ρ ^ 2) = 1 - 2 * fraction ρ := by
    unfold fraction
    field_simp
    ring
  have hs : 2 * ρ / (1 + ρ ^ 2) = 2 * (ρ / (1 + ρ ^ 2)) := by ring
  simp only [postV, postW, scatter, hc, hs, smul_add ‖v - w‖,
    smul_comm ‖v - w‖ (1 - 2 * fraction ρ), NormedSpace.norm_smul_normalize,
    drift, transverse, amplitude]
  constructor <;> module

/-- The drift is of quadratic angular order. -/
theorem drift_le (v w : Vel) (ρ : ℝ) : ‖drift v w ρ‖ ≤ ρ ^ 2 * ‖v - w‖ := by
  rw [drift, norm_smul, Real.norm_of_nonneg (fraction_bounds ρ).1, norm_sub_rev w v]
  exact mul_le_mul_of_nonneg_right (fraction_bounds ρ).2.2 (norm_nonneg _)

/-- Uniform first-order control of the fluctuation. -/
theorem transverse_le (v w : Vel) {ω : Vel} (hω : ‖ω‖ = 1) (hρ : 0 ≤ ρ) :
    ‖transverse v w ρ ω‖ ≤ ρ * ‖v - w‖ := by
  rw [transverse, norm_smul, hω, mul_one, amplitude, Real.norm_of_nonneg (by positivity),
    one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (div_le_self hρ (le_add_of_nonneg_right (sq_nonneg _)))
    (norm_nonneg _)

/-- Removing the linear transverse increment leaves a quadratic remainder.
The estimate does not depend on the phase point. -/
theorem Bounds.remainder (h : Bounds φ M) (t : ℝ) (x v w : Vel)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) {b : Vel} (hb : ‖b‖ ≤ ρ * ‖v - w‖) :
    |φ (t, x, v + (drift v w ρ + b)) - φ (t, x, v) -
      fderiv ℝ φ (t, x, v) (shift b)| ≤
      5 * M * (1 + ‖v - w‖ ^ 2) * ρ ^ 2 := by
  let z := (t, x, v)
  let a := drift v w ρ
  have hM := h.nonneg
  have ha : ‖a‖ ≤ ρ ^ 2 * ‖v - w‖ := drift_le _ _ _
  have hρ' : ρ ^ 2 ≤ ρ := by nlinarith only [hρ.1, hρ.2]
  have hab : ‖a + b‖ ≤ 2 * (ρ * ‖v - w‖) := by
    have h₁ := ha.trans (mul_le_mul_of_nonneg_right hρ' (norm_nonneg _))
    linarith only [norm_add_le a b, h₁, hb]
  have hd := Angular.quadratic_remainder h.smooth (z := z) (q := shift (a + b))
    hM (fun y _ => h.hessian y)
  have hg := ((fderiv ℝ φ z).le_opNorm (shift a)).trans
    (mul_le_mul (h.gradient z) ((norm_shift a).trans_le ha) (norm_nonneg _) hM)
  have he : shift (a + b) = shift a + shift b := by simp [shift, Prod.mk_add_mk]
  have hz : z + shift (a + b) = (t, x, v + (a + b)) := by simp [z, shift, Prod.mk_add_mk]
  rw [Real.norm_eq_abs, norm_shift, hz, he, map_add] at hd
  rw [Real.norm_eq_abs] at hg
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hab 2) hM
  have hr := mul_le_mul_of_nonneg_left
    (show ‖v - w‖ ≤ 1 + ‖v - w‖ ^ 2 by nlinarith only [sq_nonneg (‖v - w‖ - 1 / 2)])
    (mul_nonneg hM (sq_nonneg ρ))
  change |φ (t, x, v + (a + b)) - φ z - fderiv ℝ φ z (shift b)| ≤ _
  have hdp := abs_le.mp (hd.trans hq)
  have hgp := abs_le.mp hg
  apply abs_le.mpr
  constructor <;> linarith only [hdp.1, hdp.2, hgp.1, hgp.2, hr, mul_nonneg hM (sq_nonneg ρ)]

/-- Linear fluctuation in the two-particle observable. -/
def linearJump (φ : Test) (t : ℝ) (x v w : Vel) (ρ : ℝ) (ω : Vel) : ℝ :=
  fderiv ℝ φ (t, x, v) (shift (transverse v w ρ ω)) +
    fderiv ℝ φ (t, x, w) (shift (-transverse v w ρ ω))

/-- The linear pair fluctuation integrates to zero by azimuthal symmetry. -/
theorem integral_linearJump (φ : Test) (t : ℝ) (x v w : Vel) (ρ : ℝ) :
    (∫ ω, linearJump φ t x v w ρ ω ∂azimuth (v - w)) = 0 := by
  have h := (preserve_azimuth_neg (v - w)).integral_comp
    (MeasurableEquiv.neg Vel).measurableEmbedding (linearJump φ t x v w ρ)
  have hodd (ω : Vel) : linearJump φ t x v w ρ (-ω) = -linearJump φ t x v w ρ ω := by
    have h₁ (a : Vel) : shift (-a) = -shift a := by simp [shift, Prod.neg_mk]
    simp only [linearJump, transverse, smul_neg, h₁, map_neg]
    ring
  simp only [hodd, integral_neg] at h
  linarith only [h]

/-- Quadratic cancellation for the mean pair increment at each physical angle. -/
theorem Bounds.meanJump_bound (h : Bounds φ M) (t : ℝ) (x v w : Vel)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    |meanJump (fun z => φ (t, x, z)) v w ρ| ≤
      10 * M * (1 + ‖v - w‖ ^ 2) * ρ ^ 2 := by
  let ψ := fun z => φ (t, x, z)
  have hc : Continuous ψ := h.smooth.continuous.comp (f := fun z => (t, x, z)) (by fun_prop)
  have hl : Integrable (linearJump φ t x v w ρ) (azimuth (v - w)) := by
    apply integrable_azimuth_of_continuous
    unfold linearJump transverse shift
    fun_prop
  have he : meanJump ψ v w ρ =
      ∫ ω, jump ψ v w ρ ω - linearJump φ t x v w ρ ω ∂azimuth (v - w) := by
    rw [integral_sub (integrable_jump hc v w ρ) hl, integral_linearJump, sub_zero]
    rfl
  change |meanJump ψ v w ρ| ≤ _
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 10 * M * (1 + ‖v - w‖ ^ 2) * ρ ^ 2)
    (μ := azimuth (v - w)) (f := fun ω => jump ψ v w ρ ω - linearJump φ t x v w ρ ω) ?_).trans (by simp)
  · filter_upwards [ae_azimuth (v - w)] with ω hω
    have h₁ := h.remainder t x v w hρ (transverse_le v w hω.1 hρ.1.le)
    have h₂ := h.remainder t x w v hρ (b := -transverse v w ρ ω)
      (by rw [norm_neg, norm_sub_rev w v]; exact transverse_le v w hω.1 hρ.1.le)
    rw [norm_sub_rev w v] at h₂
    obtain ⟨hv, hw⟩ := post_velocities v w ω ρ
    simp only [Real.norm_eq_abs, jump, ψ, linearJump, hv, hw]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end Boltzmann.Symmetric
