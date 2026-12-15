module

public import BoltzmannBlowup.Characteristics.AngularIntegral
public import BoltzmannBlowup.Collision.Operator
public import BoltzmannBlowup.Characteristics.LossLine
public import BoltzmannBlowup.Mild.SmallData

/-!
# Gain integrated along characteristics

This is the gain part of (2.2). The outgoing Gaussian product splits
into a factor constant along the line and a one-dimensional Gaussian.
The time integral of the latter changes the relative-speed exponent
from γ to γ − 1. The diagonal of coincident velocities is null.
The bound is independent of the upper endpoint of time integration.

§2.2, `eq:line` (2.2). Main declarations `lineGain_partner_on`, `lineGain_transfer_on` and
`envelope_gain_on_line_on`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- The contribution of a single partner and direction to the gain
of the envelope along the characteristic ending at (t,x,v). -/
def lineGain (k : Kernel) (t : ℝ) (x v : Vel) (p : CollisionSpace × ℝ) : ℝ :=
  gainTerm k (envelope k p.2 (flight t p.2 x v)) (envelope k p.2 (flight t p.2 x v)) v p.1

/-- The velocity diagonal is negligible for the collision integral. -/
theorem collision_ae_ne (v : Vel) : ∀ᵐ z ∂collisionMeasure, z.1 ≠ v := by
  change ∀ᵐ z ∂(volume : Measure Vel).prod scattering, z.1 ≠ v
  exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne v)

/-- Time integral with partner and scattering direction fixed. -/
theorem lineGain_partner_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) (z : CollisionSpace)
    (hz : z.1 ≠ v) :
    (∫ s in Icc (0 : ℝ) T, lineGain k t x v (z,s)) ≤
      envelope k t x v * Real.sqrt Real.pi * angularWeight k v z.1 z.2 := by
  have hu : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
  have hg (s : ℝ) := gain_on_line k t s x v z.1 z.2.val hu
  have h := gaussian_line_bound_on T (focusY t x v) (z.1 - v) (sub_ne_zero.mpr hz)
  simp only [lineGain, gainTerm, hg, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
      (mul_nonneg (profile_pos k _).le (profile_pos k _).le))
    (Real.rpow_nonneg (norm_nonneg _) _)).trans (le_of_eq ?_)
  have hV := profile_pos k v
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [norm_sub_rev z.1 v, angularWeight, envelope, Real.rpow_sub_one hn.ne']
  field_simp

/-- Specialisation of `lineGain_partner_on` to `[0,2]`. -/
theorem lineGain_partner (k : Kernel) (t : ℝ) (x v : Vel) (z : CollisionSpace)
    (hz : z.1 ≠ v) :
    (∫ s in Icc (0 : ℝ) 2, lineGain k t x v (z,s)) ≤
      envelope k t x v * Real.sqrt Real.pi * angularWeight k v z.1 z.2 :=
  lineGain_partner_on 2 k t x v z hz

/-- A version for any restriction on the partner and direction, with
the integral of the angular weight retained explicitly. -/
theorem lineGain_transfer_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel)
    {μ : Measure CollisionSpace} [SFinite μ] (hne : ∀ᵐ z ∂μ, z.1 ≠ v)
    (hi : Integrable (fun z : CollisionSpace => angularWeight k v z.1 z.2) μ) :
    Integrable (lineGain k t x v) (μ.prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => ∫ z, lineGain k t x v (z, s) ∂μ) (Icc 0 T) ∧
    (∫ s in Icc (0 : ℝ) T, ∫ z, lineGain k t x v (z, s) ∂μ) ≤
      envelope k t x v * Real.sqrt Real.pi * ∫ z, angularWeight k v z.1 z.2 ∂μ := by
  have hm : Measurable (lineGain k t x v) := by
    unfold lineGain gainTerm envelope profile bracket focusY flight postV postW
    fun_prop
  have hn (p : CollisionSpace × ℝ) : 0 ≤ lineGain k t x v p :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg
        (mul_nonneg (profile_pos k _).le (Real.exp_pos _).le)
        (mul_nonneg (profile_pos k _).le (Real.exp_pos _).le))
  have hc (z : CollisionSpace) : Continuous (fun s : ℝ => lineGain k t x v (z,s)) := by
    have hu : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
    have hg (s : ℝ) := gain_on_line k t s x v z.1 z.2.val hu
    simp only [lineGain, gainTerm, hg]
    fun_prop
  obtain ⟨h₁, h₂, h₃⟩ := line_integral_transfer_on T hm hn hc
    (hi.const_mul (envelope k t x v * Real.sqrt Real.pi))
    (hne.mono fun z hz => lineGain_partner_on T k t x v z hz)
  rw [integral_const_mul] at h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Specialisation of `lineGain_transfer_on` to `[0,2]`. -/
theorem lineGain_transfer (k : Kernel) (t : ℝ) (x v : Vel)
    {μ : Measure CollisionSpace} [SFinite μ] (hne : ∀ᵐ z ∂μ, z.1 ≠ v)
    (hi : Integrable (fun z : CollisionSpace => angularWeight k v z.1 z.2) μ) :
    Integrable (lineGain k t x v) (μ.prod (volume.restrict (Icc 0 2))) ∧
    IntegrableOn (fun s => ∫ z, lineGain k t x v (z, s) ∂μ) (Icc 0 2) ∧
    (∫ s in Icc (0 : ℝ) 2, ∫ z, lineGain k t x v (z, s) ∂μ) ≤
      envelope k t x v * Real.sqrt Real.pi * ∫ z, angularWeight k v z.1 z.2 ∂μ :=
  lineGain_transfer_on 2 k t x v hne hi

/-- The gain estimate from (2.2) for the full range of potentials.
The constant is the one used in the small-data arithmetic. -/
theorem envelope_gain_on_line_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) :
    Integrable (lineGain k t x v) (collisionMeasure.prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => gain k (envelope k) (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, gain k (envelope k) (envelope k) s (flight t s x v) v) ≤
      4096 * envelope k t x v := by
  obtain ⟨hi, hb⟩ := angular_integral k v
  obtain ⟨h₁, h₂, h₃⟩ := lineGain_transfer_on T k t x v (collision_ae_ne v) hi
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hw : 0 ≤ envelope k t x v := mul_nonneg (profile_pos k _).le (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hw (Real.sqrt_nonneg _))).trans ?_
  rw [mul_assoc, mul_comm (4096 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [SmallData.gaussian_factor.2]) hw

/-- Specialisation of `envelope_gain_on_line_on` to `[0,2]`. -/
theorem envelope_gain_on_line (k : Kernel) (t : ℝ) (x v : Vel) :
    Integrable (lineGain k t x v) (collisionMeasure.prod (volume.restrict (Icc 0 2))) ∧
    IntegrableOn (fun s => gain k (envelope k) (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) 2) ∧
    (∫ s in Icc (0 : ℝ) 2, gain k (envelope k) (envelope k) s (flight t s x v) v) ≤
      4096 * envelope k t x v :=
  envelope_gain_on_line_on 2 k t x v

end BoltzmannBlowup
