module

public import BoltzmannBlowup.Fluid.PlaneApprox.Basic

/-!
# Fourier support of a separated field

For (3.1) and (3.3), `eq:lift` and `eq:net`, the spatial field
used by the approximation is the real part of a Fourier inverse.
The lemma `spatial_reflection` accounts for the reflected support.
Then `separated_spectrum` and `separated_support` give the exact
product formula and both support restrictions before rescaling to the
Fourier convention of the paper.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform ComplexConjugate

namespace BoltzmannBlowup.Fluid.PlaneApprox

open Lift

private theorem conjugate_fourier (f : 𝓢(Vel,ℂ)) (k : Vel) :
    𝓕 (postcompCLM Complex.conjCLE.toContinuousLinearMap f) k =
      conj (𝓕 f (-k)) := by
  rw [fourier_coe,fourier_coe,Real.fourier_eq,Real.fourier_eq,← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_neg_right,neg_neg,Circle.smul_def,smul_eq_mul,map_mul,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,postcompCLM_apply]
  rfl

/-- Taking the real part in physical space symmetrises the spectrum. -/
theorem spatial_reflection (f : 𝓢(Vel,ℂ)) (k : Vel) :
    2 * 𝓕 (complexify (realPart (𝓕⁻ f))) k = f k + conj (f (-k)) := by
  let g : 𝓢(Vel,ℂ) := 𝓕⁻ f
  have he : complexify (realPart g) + complexify (realPart g) =
      g + postcompCLM Complex.conjCLE.toContinuousLinearMap g := by
    apply SchwartzMap.ext
    intro x
    change ((g x).re : ℂ) + (g x).re = g x + conj (g x)
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,two_mul]
  have h := congrArg (fun F : 𝓢(Vel,ℂ) => 𝓕 F k) he
  rw [two_mul]
  simpa only [FourierTransform.fourier_add,add_apply,conjugate_fourier,g,
    FourierTransform.fourier_fourierInv_eq] using h

/-- Actual spatial Fourier component after real synthesis. -/
def spatialMode (u : Spectrum) (i : Fin 3) : 𝓢(Vel,ℂ) :=
  𝓕 (complexify (reconstruct u.modes i))

/-- The reflected spatial support obeys the same lower and upper radii. -/
theorem spatial_bounds (u : Spectrum) (i : Fin 3) :
    ∃ R : ℝ, ∀ k, spatialMode u i k ≠ 0 → u.radius ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
  obtain ⟨R,hR⟩ := (u.compact i).isCompact.isBounded.exists_norm_le
  have hb (k : Vel) (hk : u.modes i k ≠ 0) : u.radius ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    ⟨u.lower i k hk,hR k (subset_tsupport _ (Function.mem_support.mpr hk))⟩
  refine ⟨R,fun k hk => ?_⟩
  by_cases h : u.modes i k = 0
  · have hm : u.modes i (-k) ≠ 0 := by
      intro hz
      have he := spatial_reflection (u.modes i) k
      rw [h,hz,map_zero,add_zero] at he
      exact hk ((mul_eq_zero.mp he).resolve_left two_ne_zero)
    simpa only [norm_neg] using hb (-k) hm
  · exact hb k h

/-- Joint Fourier transform of precisely the separated field used for
the time interpolation, in the normalised frequency coordinates. -/
theorem separated_spectrum (φ : TimeProfile) (u : Spectrum) (i : Fin 3) :
    JointLift.spectrum (separated φ u).U i = fun p =>
      𝓕 (complexify φ.value) p.1 * spatialMode u i p.2 := by
  funext p
  rw [JointLift.spectrum,JointLift.transform,Measure.volume_eq_prod ℝ Vel,
    fourier_coe,Real.fourier_real_eq,spatialMode,fourier_coe,Real.fourier_eq,
    ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [JointLift.phase,JointLift.coordinate,separated_U,Pi.smul_apply,PiLp.smul_apply,
    smul_eq_mul,Spectrum.field,synthesis_apply,Complex.ofReal_mul,Circle.smul_def,
    complexify_apply,reconstruct,realPart_apply]
  rw [show -(q.1*p.1 + ⟪q.2,p.2⟫) = -(q.1*p.1) + -⟪q.2,p.2⟫ by ring,wave_add]
  unfold wave
  ring

/-- The product spectrum has compact support bounded away from the axis
of zero spatial frequency. -/
theorem separated_support (φ : TimeProfile) (u : Spectrum) (i : Fin 3) :
    HasCompactSupport (JointLift.spectrum (separated φ u).U i) ∧
    ∀ p ∈ tsupport (JointLift.spectrum (separated φ u).U i), p.2 ≠ 0 := by
  obtain ⟨R,hR⟩ := spatial_bounds u i
  have hs (p : JointLift.Space)
      (hp : p ∈ Function.support (JointLift.spectrum (separated φ u).U i)) :
      u.radius ≤ ‖p.2‖ ∧ ‖p‖ ≤ max φ.radius R := by
    rw [Function.mem_support,separated_spectrum] at hp
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact ⟨(hR p.2 h₂).1,max_le_max (φ.band p.1 h₁) (hR p.2 h₂).2⟩
  constructor
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:JointLift.Space) (max φ.radius R)) (fun p hp => ?_)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hs p hp).2
  · have ha : tsupport (JointLift.spectrum (separated φ u).U i) ⊆
        {p : JointLift.Space | u.radius ≤ ‖p.2‖} :=
      closure_minimal (fun p hp => (hs p hp).1) (isClosed_le continuous_const continuous_snd.norm)
    exact fun _ hp => norm_pos_iff.mp (u.pos.trans_le (ha hp))

end BoltzmannBlowup.Fluid.PlaneApprox
