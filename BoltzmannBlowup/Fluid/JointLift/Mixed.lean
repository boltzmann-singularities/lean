module

public import BoltzmannBlowup.Fluid.JointLift.Fourier

/-!
# Spatial transform followed by temporal inversion

For the joint lift in §3, `eq:lift`, a temporal waveform is associated
to each spatial frequency separately. We need a simultaneous majorant
as these waveforms vary. Their support in spatial frequency is compact,
and integration in space provides a single integrable time bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- Spatial Fourier transform of a time slice. -/
def mixed (f : Mode) (t : ℝ) : 𝓢(Vel,ℂ) := 𝓕 (slice f t)

/-- Integral formula for the spatial transform. -/
theorem mixed_apply (f : Mode) (t : ℝ) (k : Vel) :
    mixed f t k = ∫ x : Vel, wave (-⟪x,k⟫) * f (t,x) := by
  rw [mixed,fourier_coe,Real.fourier_eq]
  simp only [Circle.smul_def,smul_eq_mul,slice_apply,wave]

/-- Inverse spatial synthesis at a fixed time. -/
theorem of_mixed (f : Mode) (t : ℝ) (x : Vel) :
    (∫ k : Vel, wave ⟪k,x⟫ * mixed f t k) = f (t,x) := by
  have he := congrArg (fun g : 𝓢(Vel,ℂ) => g x)
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(Vel,ℂ)) (slice f t))
  simpa only [mixed,fourierInv_coe,Real.fourierInv_eq,Circle.smul_def,
    smul_eq_mul,slice_apply,wave] using he

private theorem dominate (f : Mode) :
    ∃ b : Vel → ℝ, Integrable b ∧ ∀ t x, ‖f (t,x)‖ ≤ b x := by
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
    (k := 4) (n := 0) le_rfl le_rfl f
  let C := 2 ^ (4:ℕ) * ((Finset.Iic ((4,0) : ℕ × ℕ)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨_, (integrable_one_add_norm (E := Vel) (μ := volume) (r := 4)
    (by norm_num [Vel])).const_mul C, fun t x => ?_⟩
  rw [Real.rpow_neg (by positivity),show (1+‖x‖)^(4:ℝ) = (1+‖x‖)^(4:ℕ) by norm_cast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have he := h (t,x)
  rw [norm_iteratedFDeriv_zero] at he
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le (t,x)) 1) 4)
    (norm_nonneg _)).trans he

/-- Continuity holds jointly, before performing any frequency truncation. -/
theorem mixed_continuous (f : Mode) :
    Continuous (fun p : Space => mixed f p.1 p.2) := by
  obtain ⟨b,hi,hb⟩ := dominate f
  simp_rw [mixed_apply]
  refine continuous_of_dominated (fun p => by fun_prop) (fun p => ?_) hi ?_
  · exact .of_forall fun x => by rw [norm_mul,wave_norm,one_mul]; exact hb _ _
  · exact .of_forall fun x => by fun_prop

attribute [fun_prop] mixed_continuous

/-- Common envelope in time for the spatial transforms. -/
def envelope (f : Mode) (t : ℝ) := ∫ x : Vel, ‖f (t,x)‖

/-- The common envelope has a finite time integral. -/
theorem envelope_integrable (f : Mode) : Integrable (envelope f) :=
  (show Integrable f (volume.prod volume) from f.integrable).integral_norm_prod_left

/-- The Fourier character has norm one. -/
theorem norm_mixed_le (f : Mode) (t : ℝ) (k : Vel) : ‖mixed f t k‖ ≤ envelope f t := by
  rw [mixed_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,wave_norm,one_mul,envelope]

/-- Time integrability at every spatial frequency. -/
theorem mixed_integrable (f : Mode) (k : Vel) :
    Integrable (fun t => mixed f t k) := by
  have hc := (mixed_continuous f).comp (continuous_id.prodMk (continuous_const (y := k)))
  exact (envelope_integrable f).mono' hc.aestronglyMeasurable
    (.of_forall fun t => norm_mixed_le f t k)

/-- Fubini identifies the temporal transform of every spatial mode with the joint transform. -/
theorem time_transform (f : Mode) (ξ : ℝ) (k : Vel) :
    𝓕 (fun t => mixed f t k) ξ = transform f (ξ,k) := by
  have hi : Integrable (fun p : Space => wave (-phase p (ξ,k)) * f p)
      (volume.prod volume) := by
    refine f.integrable.norm.mono' (by unfold phase; fun_prop) (.of_forall fun p => ?_)
    simp only [norm_mul,wave_norm,one_mul,le_refl]
  rw [Real.fourier_real_eq,transform,Measure.volume_eq_prod ℝ Vel,integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [mixed_apply,Circle.smul_def,smul_eq_mul,← integral_const_mul]
  simp only [phase,neg_add,wave_add,mul_assoc]
  rfl

/-- At fixed spatial frequency the joint spectrum yields a temporal Schwartz mode. -/
def frequencyLine (g : Mode) (k : Vel) : 𝓢(ℝ,ℂ) :=
  compCLM ℝ (g := fun t : ℝ => (t,k))
    (show Function.HasTemperateGrowth (fun t : ℝ => (t,k)) from by
      have h := (Function.HasTemperateGrowth.const (E := ℝ) ((0:ℝ),k)).add
        (ContinuousLinearMap.inl ℝ ℝ Vel).hasTemperateGrowth
      convert h using 1
      funext t
      simp)
    ⟨1,1,fun t => by
      rw [pow_one,one_mul]
      exact (norm_fst_le (t,k)).trans (le_add_of_nonneg_left zero_le_one)⟩ g

private theorem time_inverse {f : Mode} {g : Mode} (hf : transform f = g) (t : ℝ) (k : Vel) :
    mixed f t k = ∫ ξ : ℝ, wave (t*ξ) * g (ξ,k) := by
  have hc := (mixed_continuous f).comp (continuous_id.prodMk (continuous_const (y := k)))
  change Continuous (fun s => mixed f s k) at hc
  have he : 𝓕 (fun s => mixed f s k) = ⇑(frequencyLine g k) :=
    funext fun ξ => (time_transform f ξ k).trans (congrFun hf (ξ,k))
  have hi : Integrable (𝓕 (fun s => mixed f s k)) := by
    rw [he]
    exact (frequencyLine g k).integrable
  have hu := congrFun (hc.fourierInv_fourier_eq (mixed_integrable f k) hi) t
  rw [he,Real.fourierInv_eq] at hu
  refine hu.symm.trans ?_
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [Real.inner_apply,mul_comm ξ,Circle.smul_def,smul_eq_mul]
  rfl

/-- Joint synthesis, evaluated by first inverting in the temporal variable. -/
theorem mixed_inverse (g : Mode) (t : ℝ) (k : Vel) :
    mixed (inverse g) t k = ∫ ξ : ℝ, wave (t*ξ) * g (ξ,k) :=
  time_inverse (transform_inverse g) t k

/-- Any frequency line disjoint from the support vanishes identically in time. -/
theorem mixed_zero {g : Mode} {k : Vel} (h : ∀ ξ : ℝ, g (ξ,k) = 0) (t : ℝ) :
    mixed (inverse g) t k = 0 := by
  simp only [mixed_inverse,h,mul_zero,integral_zero]

end BoltzmannBlowup.Fluid.JointLift
