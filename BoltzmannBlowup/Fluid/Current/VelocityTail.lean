module

public import BoltzmannBlowup.Fluid.Current.VelocityWeak
public import BoltzmannBlowup.Fluid.Renormalized.Finite
public import BoltzmannBlowup.Fluid.LerayEntropy.Deviation

/-!
# First moments of the quadratic fluctuation

For the identification in Remark 4 of `sec:conclude`, the current
contains a quadratic term εh²v in addition to the momentum of the
square-root fluctuation h. The estimates `quadratic_weight` and
`Family.quadratic_moment` make this term small on each spatial ball,
uniformly at all nonnegative times. We separate the regions above
and below the velocity threshold 1/√ε.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging Renormalized

variable {ε a : ℝ}

private theorem weighted_entropy (v : Vel) (ha : 0 ≤ a) :
    ‖v‖ * a ≤ 4 * (entropyTerm v a + tail v) := by
  have h := energy_dom v ha
  rw [Real.rpow_two, bracket_sq, abs_of_nonneg ha] at h
  exact (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (‖v‖ - 1)]) ha).trans h

private theorem weighted_root (v : Vel) (ha : 0 ≤ a) :
    ‖v‖ * (Real.sqrt a - sqrtM v)^2 ≤ 4 * entropyTerm v a + 8 * tail v := by
  have h := weighted_entropy v (M_pos v).le
  rw [show entropyTerm v (M v) = 0 by simp [entropyTerm, (M_pos v).ne']] at h
  have hs : (Real.sqrt a - sqrtM v)^2 ≤ a + M v := by
    linarith only [Real.sq_sqrt ha, sqrtM_sq v,
      mul_nonneg (Real.sqrt_nonneg a) (sqrtM_pos v).le]
  linarith only [h, weighted_entropy v ha, mul_le_mul_of_nonneg_left hs (norm_nonneg v)]

/-- A fixed integrable Gaussian majorant for the high-velocity errors. -/
def tailWeight (v : Vel) := 8 * (‖v‖^3 * tail v)

/-- The Gaussian majorant is integrable. -/
theorem tailWeight_integrable : Integrable tailWeight := by
  have he (v : Vel) : tailWeight v =
      (8 * sqrtM 0 * Real.exp (1/4)) * (‖v‖^3 * sqrtM v) := by
    have h : tail v = (sqrtM 0 * Real.exp (1/4)) * sqrtM v := by
      rw [tail, ← sqrtM_sq, Real.rpow_two, bracket_sq, sq, mul_assoc,
        mul_comm (_ * Real.exp (1/4)) (sqrtM v)]
      congr 1
      rw [sqrtM_eq, sqrtM_eq, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero, zero_div,
        Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [tailWeight, h]
    ring
  rw [show tailWeight = _ from funext he]
  exact (integrable_norm_pow_mul_sqrtM 3).const_mul _

/-- The weighted error is controlled by the square of the fluctuation,
the entropy and a fixed integrable weight. -/
theorem quadratic_weight (hε : 0 < ε) (v : Vel) (ha : 0 ≤ a) :
    let d := (Real.sqrt a - sqrtM v) / ε
    ε * d^2 * ‖v‖ ≤ Real.sqrt ε * d^2 +
      4 * (entropyTerm v a / ε) + Real.sqrt ε * tailWeight v := by
  intro d
  have hs := Real.sqrt_pos.mpr hε
  have hq := Real.sq_sqrt hε.le
  have hp := tail_pos v
  have hn := entropy_nonneg v ha
  rcases le_total (Real.sqrt ε * ‖v‖) 1 with h | h
  · have he : ε * ‖v‖ ≤ Real.sqrt ε := by
      linarith only [mul_le_mul_of_nonneg_left h hs.le,
        congrArg (· * ‖v‖) hq]
    have ht : 0 ≤ tailWeight v := by unfold tailWeight; positivity
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg d),
      div_nonneg hn hε.le, mul_nonneg hs.le ht]
  · have hb : 1 ≤ ε * Real.sqrt ε * ‖v‖^3 := by
      rw [show ε * Real.sqrt ε = Real.sqrt ε ^ 3 by rw [pow_succ, hq]]
      simpa only [mul_pow] using (one_le_pow₀ (n := 3) h)
    have he := mul_le_mul_of_nonneg_right hb hp.le
    have hr : ε * (ε * d^2 * ‖v‖) = ‖v‖ * (Real.sqrt a - sqrtM v)^2 := by
      unfold d
      field_simp
    apply le_of_mul_le_mul_left _ hε
    rw [hr, mul_add, mul_add, mul_left_comm ε 4, mul_div_cancel₀ _ hε.ne', tailWeight]
    linarith only [weighted_root v ha, he,
      mul_nonneg hε.le (mul_nonneg hs.le (sq_nonneg d))]

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C t : ℝ}

/-- Absolute value of the quadratic contribution to the current. -/
def quadraticMoment (ε : ℝ) (G : Gas) (t : ℝ) (z : Phase) :=
  ε * fluct ε G t z.1 z.2 ^ 2 * ‖z.2‖

/-- Explicit, time-independent upper bound on the spatially local error. -/
def quadraticBound (C R ε : ℝ) :=
  Real.sqrt ε * C + 4 * (C * ε) +
    Real.sqrt ε * ∫ z, tailWeight z.2 ∂localVolume R

/-- The error bound tends to zero with the Knudsen number. -/
theorem Family.quadratic_limit (ha : Family e F C) (R : ℝ) :
    Tendsto (fun n => quadraticBound C R (e n)) atTop (𝓝 0) := by
  have h := ((ha.small.sqrt.mul_const C).add ((ha.small.const_mul C).const_mul 4)).add
    (ha.small.sqrt.mul_const (∫ z, tailWeight z.2 ∂localVolume R))
  simpa only [quadraticBound, Real.sqrt_zero, zero_mul, mul_zero, add_zero] using h

/-- Time-uniform smallness of the velocity-weighted quadratic contribution. -/
theorem Family.quadratic_moment (ha : Family e F C) (n : ℕ) (ht : 0 ≤ t) (R : ℝ) :
    Integrable (quadraticMoment (e n) (F n) t) (localVolume R) ∧
      (∫ z, quadraticMoment (e n) (F n) t z ∂localVolume R) ≤ quadraticBound C R (e n) := by
  have hi := ha.fluct_slice n ht
  have he := (ha.solution n t ht).finiteEntropy (t := t) ⟨ht, le_rfl⟩
  have ht' : Integrable (fun z => tailWeight z.2) (localVolume R) :=
    tailWeight_integrable.comp_snd (BV R)
  let b := fun z : Phase => entropyTerm z.2 (F n t z.1 z.2)
  have hb : Integrable b (localVolume R) := he.local_int R
  let g := fun z : Phase => fluct (e n) (F n) t z.1 z.2 ^ 2
  have hg : Integrable g (localVolume R) := hi.int.mono_measure (localVolume_le R)
  have h₁ := hg.const_mul (Real.sqrt (e n))
  have h₂ := (hb.div_const (e n)).const_mul 4
  have h₃ := ht'.const_mul (Real.sqrt (e n))
  let d := quadraticMoment (e n) (F n) t
  have hm : Measurable d :=
    ((hi.meas.pow_const 2).const_mul _).mul measurable_snd.norm
  have hd : ∀ᵐ z ∂localVolume R, ‖d z‖ ≤ Real.sqrt (e n) * g z +
      4 * (b z / e n) + Real.sqrt (e n) * tailWeight z.2 := by
    filter_upwards [he.local_nonneg R] with z hz
    have he' := ha.positive n
    rw [Real.norm_of_nonneg (show 0 ≤ d z by unfold d quadraticMoment; positivity)]
    exact quadratic_weight he' _ hz
  have hd' : Integrable d (localVolume R) :=
    ((h₁.add h₂).add h₃).mono' hm.aestronglyMeasurable hd
  refine ⟨hd', (integral_mono_ae hd' ((h₁.add h₂).add h₃)
    (hd.mono fun z hz => (le_abs_self _).trans hz)).trans ?_⟩
  rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂]
  have hI : (∫ z, g z ∂localVolume R) ≤ C := by
    rw [localVolume, Measure.restrict_prod_eq_prod_univ]
    exact (setIntegral_le_integral hi.int (.of_forall fun _ => sq_nonneg _)).trans hi.le
  have hE : (∫ z, b z ∂localVolume R) / e n ≤ C * e n := by
    rw [div_le_iff₀ (ha.positive n), mul_assoc, ← sq]
    exact (he.local_le R).trans (ha.entropy n)
  simp only [quadraticBound, integral_const_mul, integral_div]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hE (by norm_num))) _

end BoltzmannBlowup.Fluid.LerayEntropy
