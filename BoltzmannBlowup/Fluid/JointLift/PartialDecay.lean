module

public import BoltzmannBlowup.Fluid.JointLift.Partial
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rapid decay of the partial inverse

In the formula of §3, `eq:liftdecay`, partial inversion of a compact
coefficient must be a Schwartz function including its velocity
parameter. Integration by parts in the frequency direction pointing
toward the physical point pays for one weight at a time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Partial

/-- The diagonal of the phase form controls the square of the product norm. -/
theorem phase_diagonal (x : Space) : ‖x‖^2 ≤ phase x x := by
  rw [phase,real_inner_self_eq_norm_sq,Prod.norm_def,Real.norm_eq_abs,max_def]
  split
  · exact le_add_of_nonneg_left (mul_self_nonneg _)
  · rw [sq_abs,sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

namespace Symbol

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (a : Symbol V)

/-- Differentiation of a coefficient in the frequency variables. -/
def freqDeriv : Symbol (Space →L[ℝ] V) where
  val p := (fderiv ℝ a.val p).comp (ContinuousLinearMap.inl ℝ Space Vel)
  smooth := (a.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  compact := (a.compact.fderiv ℝ).comp_left
    (g := fun L : Base →L[ℝ] V => L.comp (ContinuousLinearMap.inl ℝ Space Vel)) (by simp)

/-- Fourier integration by parts for the velocity-parametrised inverse. -/
theorem ibp (q : Base) (v : Space) :
    a.freqDeriv.synth q v = -(phase v q.1 • ((2*π*Complex.I : ℂ) • a.synth q)) := by
  let f := fun p : Space => wave (phase p q.1)
  let g := fun p : Space => a.val (p,q.2)
  have hf (p : Space) := wave_hasFDerivAt (pairing.flip q.1) p
  simp only [ContinuousLinearMap.flip_apply,pairing_apply] at hf
  have hg (p : Space) : HasFDerivAt g (a.freqDeriv.val (p,q.2)) p := by
    have hq : HasFDerivAt (fun x : Space => (x,q.2)) (ContinuousLinearMap.inl ℝ Space Vel) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const q.2 p)
    exact ((a.smooth.differentiable (by simp)) (p,q.2)).hasFDerivAt.comp p hq
  have h₁ : (fun p => fderiv ℝ f p v • g p) =
      fun p => phase v q.1 • ((2*π*Complex.I : ℂ) • a.integrand q p) := by
    funext p
    rw [show fderiv ℝ f p = _ from (hf p).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.flip_apply,pairing_apply,
      integrand,g,smul_assoc,mul_smul]
  have h₂ : (fun p => f p • fderiv ℝ g p v) =
      fun p => a.freqDeriv.integrand q p v := by
    funext p
    rw [(hg p).fderiv]
    rfl
  have h₁i : Integrable (fun p => fderiv ℝ f p v • g p) := by
    rw [h₁]
    exact ((a.integrand_int q).smul (2*π*Complex.I : ℂ)).smul (phase v q.1)
  have h₂i : Integrable (fun p => f p • fderiv ℝ g p v) := by
    rw [h₂]
    exact (ContinuousLinearMap.apply ℝ V v).integrable_comp (a.freqDeriv.integrand_int q)
  let : (volume : Measure Space).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Vel]
    infer_instance
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁i h₂i (a.integrand_int q)
    (fun p _ => (hf p).differentiableAt) (fun p _ => (hg p).differentiableAt)
  rw [h₁,h₂,integral_smul,integral_smul] at he
  rw [synth,ContinuousLinearMap.integral_apply (a.freqDeriv.integrand_int q)]
  exact he

private theorem weight_step (q : Base) :
    ‖q.1‖ * ‖a.synth q‖ ≤ ‖a.freqDeriv.synth q‖ := by
  have h₀ : 0 ≤ phase q.1 q.1 := (sq_nonneg _).trans (phase_diagonal _)
  have h := (a.freqDeriv.synth q).le_opNorm q.1
  rw [a.ibp,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀,norm_smul,norm_mul,
    Complex.norm_I,mul_one,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at h
  by_cases hq : ‖q.1‖ = 0
  · simp [hq]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq))
  calc
    _ = ‖q.1‖^2 * ‖a.synth q‖ := by ring
    _ ≤ phase q.1 q.1 * (2*π * ‖a.synth q‖) := by
      gcongr
      · exact phase_diagonal _
      · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    _ ≤ _ := h.trans_eq (mul_comm _ _)

private theorem bounded : ∃ C, ∀ q, ‖a.synth q‖ ≤ C := by
  obtain ⟨b,hb,he⟩ := a.majorant
  exact ⟨∫ p, b p,fun q => (norm_integral_le_integral_norm _).trans
    (integral_mono (a.integrand_int q).norm hb (he q))⟩

private theorem time_space_decay (k : ℕ) : ∃ C, ∀ q, ‖q.1‖^k * ‖a.synth q‖ ≤ C := by
  induction k generalizing V with
  | zero => simpa only [pow_zero,one_mul] using a.bounded
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih a.freqDeriv
    refine ⟨C,fun q => ?_⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (a.weight_step q) (by positivity)).trans (hC q)

/-- Decay in time-space, uniformly in velocity, and compact velocity support. -/
theorem synth_decay (k : ℕ) : ∃ C, ∀ q, ‖q‖^k * ‖a.synth q‖ ≤ C := by
  obtain ⟨B,hB⟩ := a.bounded
  obtain ⟨C,hC⟩ := a.time_space_decay k
  obtain ⟨R,hR⟩ := a.compact.isCompact.isBounded.subset_closedBall (0:Base)
  refine ⟨max C (max 0 (R^k * B)), fun q => ?_⟩
  rcases le_total ‖q.2‖ ‖q.1‖ with h|h
  · rw [Prod.norm_def,max_eq_left h]
    exact (hC q).trans (le_max_left _ _)
  · rw [Prod.norm_def,max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    by_cases hr : ‖q.2‖ ≤ R
    · refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr k) (hB q) (norm_nonneg _)
        (pow_nonneg ((norm_nonneg _).trans hr) _)
    · have hz (p : Space) : a.val (p,q.2) = 0 := by
        by_contra hn
        have hd := hR (show (p,q.2) ∈ tsupport a.val from subset_closure hn)
        rw [mem_closedBall,dist_zero_right] at hd
        exact hr ((norm_snd_le (p,q.2)).trans hd)
      simp only [synth,integrand,hz,smul_zero,integral_zero,norm_zero,mul_zero,le_max_iff,
        le_refl,true_or]

/-- Every partial inverse is a Schwartz function jointly with the parameter. -/
def schwartz : 𝓢(Base,V) where
  toFun := a.synth
  smooth' := a.synth_smooth
  decay' := by
    intro k n
    induction n generalizing V with
    | zero => simpa only [norm_iteratedFDeriv_zero] using a.synth_decay k
    | succ n ih =>
      simp_rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ a.synth = a.gradient.synth from funext fun q => (a.hasFDerivAt q).fderiv]
      exact ih a.gradient

end Symbol
end Partial

end BoltzmannBlowup.Fluid.JointLift
