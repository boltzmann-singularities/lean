module

public import BoltzmannBlowup.Fluid.JointLift.PlaneMoment

/-!
# Recovering every frequency of the prescribed field

At fixed spatial frequency we attach the transport oscillation to
the time-frequency trace of the full joint spectrum. The plane moment
in `eq:lift` removes precisely the spatial multiplier and leaves the
temporal inverse transform of that spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- Smoothness of the normalised Fourier character. -/
theorem wave_smooth : ContDiff ℝ ∞ wave := by
  rw [show wave = fun x : ℝ => Complex.exp ((2 * π * x : ℝ) * Complex.I) from
    funext Real.fourierChar_apply]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)

namespace Spectrum

variable (u : Spectrum) {K : ℝ}

/-- The oscillatory triple on the frequency line through k. -/
def traceMode (hK : u.threshold ≤ K) (s : ℝ) (y k : Vel) : Plane.Trace k K where
  val i ξ := wave ⟪k,y⟫ * (wave (s*ξ) * u.weighted i (ξ,k))
  smooth i := contDiff_const.mul ((wave_smooth.comp (contDiff_const.mul contDiff_id)).mul
    (((u.weighted i).smooth ⊤).comp (contDiff_id.prodMk contDiff_const)))
  central i ξ h :=
    (u.central hK i ξ k (fun hn => h (by simp [u.weighted_apply,hn]))).2
  transverse ξ := by
    simp only [mul_left_comm (k _ : ℂ) (wave _),← Finset.mul_sum,u.weighted_transverse (ξ,k),
      mul_zero]

/-- The sampled symbol with transport phase equals the density of the trace. -/
theorem oscillation_eq (hK : u.threshold ≤ K) (s : ℝ) (y k z : Vel) :
    u.symbol.oscillation K s y k z = (u.traceMode hK s y k).density z := by
  simp only [Partial.Symbol.oscillation,u.sample_eq hK,Finset.mul_sum,mul_smul_comm,
    Plane.Trace.density,traceMode]

/-- Cancellation of the multiplier by the axial Jacobian. -/
theorem trace_inverse (hK : u.threshold ≤ K) (s : ℝ) (y k : Vel) (i : Fin 3) :
    (∫ ξ, (u.traceMode hK s y k).val i ξ) =
      ‖k‖ • (wave ⟪k,y⟫ * mixed (inverse (u.modes i)) s k) := by
  rw [mixed_inverse,← integral_const_mul,← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [traceMode,u.weighted_apply,mul_smul_comm]

/-- Zero density before the spatial inverse. -/
theorem plane_mass (hK : u.threshold ≤ K) (s : ℝ) (y k : Vel) :
    (∫ z, u.symbol.oscillation K s y k z) = 0 := by
  simp_rw [u.oscillation_eq hK]
  by_cases hk : k = 0
  · subst k
    simp [Plane.Trace.density,traceMode,u.weighted_apply]
  exact (u.traceMode hK s y k).mass (zero_lt_one.trans_le (u.one_le.trans hK)) hk

/-- Exact current in each frequency plane, including the zero frequency. -/
theorem plane_current (hK : u.threshold ≤ K) (s : ℝ) (y k : Vel) (i : Fin 3) :
    (∫ z, u.symbol.oscillation K s y k z * (z i : ℂ)) =
      K^3 • (wave ⟪k,y⟫ * mixed (inverse (u.modes i)) s k) := by
  simp_rw [u.oscillation_eq hK]
  by_cases hk : k = 0
  · subst k
    have hz (ξ : ℝ) : u.modes i (ξ,0) = 0 := by
      by_contra hn
      simpa using (u.central hK i ξ 0 hn).1
    simp [Plane.Trace.density,traceMode,u.weighted_apply,mixed_zero hz]
  rw [(u.traceMode hK s y k).current (zero_lt_one.trans_le (u.one_le.trans hK)) hk i,
    u.trace_inverse hK,smul_smul (K^2 / ‖k‖),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk),
    smul_smul,show K*K^2 = K^3 by ring]

/-- Transported mass cancellation for the transverse lift. -/
theorem plane_density (hK : u.threshold ≤ K) (s : ℝ) (y : Vel) :
    (∫ z, average u.symbol.physical K (y + s • z,z)) = 0 := by
  have he := u.symbol.moment (zero_lt_one.trans_le (u.one_le.trans hK)) s y
    (φ := fun _ => 1) continuous_const
  simpa only [mul_one,Complex.ofReal_one,u.plane_mass hK,integral_zero,Complex.zero_re,
    mul_zero] using he

/-- Pointwise recovery of the transported current for the transverse lift. -/
theorem plane_recovery (hK : u.threshold ≤ K) (s : ℝ) (y : Vel) :
    (∫ z, average u.symbol.physical K (y + s • z,z) • z) = field u.modes s y := by
  have hk := u.one_le.trans hK
  have hp := zero_lt_one.trans_le hk
  have hi := observable_integrable (average_smooth u.symbol.physical hk).continuous
    (fun y z => average_support _ u.symbol_shell hp (y,z)) s y continuous_id
  simp only [id_eq] at hi
  apply PiLp.ext
  intro i
  let L : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ z, average u.symbol.physical K (y + s • z,z) • z) = _
  rw [← L.integral_comp_comm hi]
  simp only [map_smul,smul_eq_mul]
  rw [u.symbol.moment hp s y L.continuous,field_apply]
  change (K⁻¹)^3 * (∫ k, ∫ z, u.symbol.oscillation K s y k z * (z i : ℂ)).re = _
  simp_rw [u.plane_current hK]
  rw [integral_smul,of_mixed,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp

end Spectrum

end BoltzmannBlowup.Fluid.JointLift
