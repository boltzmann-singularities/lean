module

public import BoltzmannBlowup.Fluid.JointLift.Fourier

/-!
# Partial inversion with a compact parameter

In the transverse version of `eq:lift` the multiplier depends on
the scaled velocity. We invert in four frequencies while retaining
the velocity as a parameter. Differentiation in all variables at once
amounts to replacing the compact coefficient by another one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Partial

/-- Time-space paired with one scaled velocity, on either side of partial inversion. -/
abbrev Base := Space × Vel

/-- Continuous bilinear form of the four-dimensional phase. -/
def pairing : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp coordinates.symm.toContinuousLinearMap
    coordinates.symm.toContinuousLinearMap

/-- Formula for the time-space bilinear form. -/
theorem pairing_apply (p q : Space) : pairing p q = phase p q := phase_eq p q

/-- Derivative of the inverse character pulled back by a real linear functional. -/
theorem wave_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (q : E) :
    HasFDerivAt (fun p => wave (L p))
      (L.smulRight (2 * π * Complex.I * wave (L q))) q := by
  exact (Real.hasDerivAt_fourierChar (L q)).hasFDerivAt.comp q L.hasFDerivAt

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Smooth compact coefficient of a partial inverse. -/
structure Symbol (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  /-- The amplitude as a function of joint frequency and scaled velocity. -/
  val : Base → V
  /-- Smoothness including the velocity parameter. -/
  smooth : ContDiff ℝ ∞ val
  /-- Compact support including the velocity parameter. -/
  compact : HasCompactSupport val

namespace Symbol

variable (a : Symbol V)

/-- The integrand of the partial inverse. -/
def integrand (q : Base) (p : Space) := wave (phase p q.1) • a.val (p,q.2)

/-- Partial inversion leaving the final velocity coordinate alone. -/
def synth (q : Base) : V := ∫ p, a.integrand q p

/-- A single majorant for all physical points and velocities. -/
theorem majorant : ∃ b : Space → ℝ, Integrable b ∧ ∀ q p, ‖a.integrand q p‖ ≤ b p := by
  let S := Prod.fst '' tsupport a.val
  have hc : IsCompact S := a.compact.isCompact.image continuous_fst
  obtain ⟨C,hC⟩ := a.compact.exists_bound_of_continuous a.smooth.continuous
  refine ⟨S.indicator (fun _ => C), (integrable_indicator_iff hc.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hc), fun q p => ?_⟩
  rw [integrand,norm_smul,wave_norm,one_mul]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    exact hC _
  · have he : (p,q.2) ∉ tsupport a.val := fun h => hp ⟨_,h,rfl⟩
    rw [indicator_of_notMem hp,image_eq_zero_of_notMem_tsupport he,norm_zero]

/-- Absolute convergence of each partial inverse. -/
theorem integrand_int (q : Base) : Integrable (a.integrand q) := by
  obtain ⟨b,hb,he⟩ := a.majorant
  have hc := a.smooth.continuous
  exact hb.mono' (by unfold integrand phase; fun_prop) (.of_forall (he q))

/-- Velocity part of a differential in time-space and velocity. -/
def velocity : Base →L[ℝ] Base :=
  (ContinuousLinearMap.inr ℝ Space Vel).comp (ContinuousLinearMap.snd ℝ Space Vel)

/-- Linear form obtained by differentiating the phase in time-space. -/
def frequency (p : Space) : Base →L[ℝ] ℝ :=
  (pairing p).comp (ContinuousLinearMap.fst ℝ Space Vel)

/-- The coefficient after differentiation in all physical variables. -/
def gradient : Symbol (Base →L[ℝ] V) where
  val p := (fderiv ℝ a.val p).comp velocity +
    (frequency p.1).smulRight ((2 * π * Complex.I : ℂ) • a.val p)
  smooth := by
    have h := (a.smooth.fderiv_right (m := ∞) (by simp)).clm_comp
      (contDiff_const (c := velocity))
    have he : ContDiff ℝ ∞ (fun p : Base => frequency p.1) :=
      (pairing.contDiff.comp contDiff_fst).clm_comp contDiff_const
    exact h.add (he.smulRight (contDiff_const.smul a.smooth))
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact a.compact.isCompact
    intro p hp
    by_contra he
    have hd := fderiv_of_notMem_tsupport ℝ he
    exact hp (by simp [hd,image_eq_zero_of_notMem_tsupport he])

/-- Product rule for the inverse character and the smooth compact coefficient. -/
theorem integrand_hasFDerivAt (p : Space) (q : Base) :
    HasFDerivAt (fun x => a.integrand x p) (a.gradient.integrand q p) q := by
  have he : HasFDerivAt (fun x : Base => (p,x.2)) velocity q :=
    (hasFDerivAt_const p q).prodMk (ContinuousLinearMap.snd ℝ Space Vel).hasFDerivAt
  have hd := ((a.smooth.differentiable (by simp)) (p,q.2)).hasFDerivAt.comp q he
  have hw := wave_hasFDerivAt (frequency p) q
  have hf (x : Base) : frequency p x = phase p x.1 := pairing_apply _ _
  simp only [hf] at hw
  convert! hw.smul hd using 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [integrand,gradient,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    smul_add,Function.comp_apply]
  rw [smul_assoc,mul_smul (2 * π * Complex.I : ℂ) (wave _),smul_comm (wave _) ((frequency p) x),
    smul_comm (wave _) (2 * π * Complex.I : ℂ)]

/-- The derivative of a partial inverse is again a partial inverse. -/
theorem hasFDerivAt (q : Base) : HasFDerivAt a.synth (a.gradient.synth q) q := by
  obtain ⟨b,hb,he⟩ := a.gradient.majorant
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := a.integrand) (F' := a.gradient.integrand) (univ_mem)
    (.of_forall fun x => (a.integrand_int x).aestronglyMeasurable)
    (a.integrand_int q) (a.gradient.integrand_int q).aestronglyMeasurable
    (.of_forall fun p x _ => he x p) hb (.of_forall fun p x _ => a.integrand_hasFDerivAt p x)

/-- Differentiation may be iterated to every finite order. -/
theorem synth_smooth : ContDiff ℝ ∞ a.synth := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
    simpa only [Nat.cast_zero,contDiff_zero] using
      (show Continuous a.synth from continuous_iff_continuousAt.mpr
        fun q => (a.hasFDerivAt q).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun q => (a.hasFDerivAt q).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ a.synth = a.gradient.synth from funext fun q => (a.hasFDerivAt q).fderiv]
    exact ih a.gradient

end Symbol
end Partial

end BoltzmannBlowup.Fluid.JointLift
