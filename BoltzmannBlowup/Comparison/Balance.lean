module

public import BoltzmannBlowup.Comparison.Pointwise
public import BoltzmannBlowup.Conservation.Balance

/-!
# Weighted cancellation in the comparison

The phase-space integration in §2.4 of Theorem 1 (`theo:main`) is
performed on the moving characteristics. We first obtain finite
weighted gain from the identity with weighted loss. We then apply
Fubini to these terms separately and cancel them on each time slice.
The procedure applies to the first gas and its common part with a
competitor.

Main declarations `transported_integral`, `diagonal_cancellation` and `residual_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Comparison

variable {k : Kernel} {R t T : ℝ} {f h : Gas}

/-- Product of time measure on the slab with phase volume. -/
abbrev slab (t : ℝ) : Measure (ℝ × Vel × Vel) :=
  (volume.restrict (Icc 0 t)).prod (volume.prod volume)

/-- The gain has the same finite phase integral with weight `V²` as
the loss, provided the loss has a finite phase integral. -/
theorem gain_balance (hf : GasBall k R f) (ht : t ≠ 1)
    (hL : Integrable (weighted (sink k f f) t) (volume.prod volume)) :
    Integrable (weighted (gain k f f) t) (volume.prod volume) ∧
    total (gain k f f) t = total (sink k f f) t := by
  let μ := (volume : Measure Vel).prod (volume : Measure Vel)
  have hmG : AEStronglyMeasurable (weighted (gain k f f) t) μ :=
    (weighted_slice hf.gain_measurable t).aestronglyMeasurable
  have hmL : AEStronglyMeasurable (weighted (sink k f f) t) μ := hL.aestronglyMeasurable
  have hnG : 0 ≤ᵐ[μ] weighted (gain k f f) t :=
    Eventually.of_forall fun z => weighted_nonneg (hf.gain_nonneg t) z
  have hnL : 0 ≤ᵐ[μ] weighted (sink k f f) t :=
    Eventually.of_forall fun z => weighted_nonneg (sink_nonneg k (hf.nonneg t) (hf.nonneg t)) z
  have he : (∫⁻ z, ENNReal.ofReal (weighted (gain k f f) t z) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (weighted (sink k f f) t z) ∂μ := by
    rw [lintegral_prod _ hmG.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hmL.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    have hb : Measurable (f t x) := by
      have hm : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) := hf.1
      simpa only [Function.comp_def] using
        hm.comp (show Measurable (fun v : Vel => (t,x,v)) by fun_prop)
    refine collision_balance k f t x (fun v => bracket v ^ 2) hb (hf.nonneg t x)
      (by unfold bracket; fun_prop) (fun _ => sq_nonneg _) ?_
      (hf.gain_integrable t x) (hf.loss_integrable ht x)
    intro v w σ hσ
    simp only [bracket_sq]
    linarith only [collision_energy v w σ hσ]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmG hnG).mp ?_, ?_⟩
  · rw [he]
    exact (lintegral_ofReal_ne_top_iff_integrable hmL hnL).mpr hL
  · unfold total
    rw [integral_eq_lintegral_of_nonneg_ae hnG hmG,
      integral_eq_lintegral_of_nonneg_ae hnL hmL, he]

/-- Pulling the time-parameterised phase integral back to free lines
preserves measurability. -/
theorem transported_measurable (hf : BorelGas f) : Measurable (transported f) := by
  have h := (weighted_measurable hf).comp (show Measurable (fun z : ℝ × Vel × Vel =>
      (z.1,z.2.1 + z.1 • z.2.2,z.2.2)) by fun_prop)
  unfold transported
  simpa only [Function.comp_def] using h

/-- An integrable upper bound on the phase integral of a nonnegative
gas gives joint integrability after free transport. -/
theorem transported_integrable {B : ℝ → ℝ} (hf : BorelGas f)
    (hn : ∀ s ∈ Icc 0 t, ∀ x v, 0 ≤ f s x v)
    (hB : IntegrableOn B (Icc 0 t))
    (hb : ∀ s ∈ Icc 0 t, Integrable (weighted f s) (volume.prod volume) ∧ total f s ≤ B s) :
    Integrable (transported f) (slab t) := by
  have hm : AEStronglyMeasurable (transported f) (slab t) :=
    (transported_measurable hf).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (measurePreserving_flight_shear s).integrable_comp_of_integrable (hb s hs).1
  · refine hB.integrable.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hn' (z : Vel × Vel) : 0 ≤ transported f (s,z) :=
      weighted_nonneg (hn s hs) (z.1 + s • z.2,z.2)
    have he (z : Vel × Vel) : ‖transported f (s,z)‖ = transported f (s,z) :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (hn' z))
    have hz : 0 ≤ ∫ z : Vel × Vel, transported f (s,z) ∂volume.prod volume :=
      integral_nonneg hn'
    simp only [he, Real.norm_eq_abs, abs_of_nonneg hz]
    exact (integral_flight_shear s (weighted f s)).le.trans (hb s hs).2

/-- Fubini and invariance under the characteristic shear. -/
theorem transported_integral (hi : Integrable (transported f) (slab t)) :
    (∫ p, transported f p ∂slab t) = ∫ s in Icc 0 t, total f s := by
  rw [integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun s => integral_flight_shear s (weighted f s))

/-- Phase moment integrability on each time slice and integrability
of the total as a function of time. -/
structure FiniteSlab (f : Gas) (t : ℝ) : Prop where
  /-- Finite mass and kinetic energy at each time. -/
  slice : ∀ s ∈ Icc 0 t, Integrable (weighted f s) (volume.prod volume)
  /-- Time integrability of the phase total. -/
  time : IntegrableOn (total f) (Icc 0 t)

/-- Absolute spacetime integrability of the signed collision operator
with weight `V²` and zero spacetime integral for every compact pre-focus
slab, even for a gas that is not a solution. -/
theorem diagonal_cancellation (hf : GasBall k R f) (hi : FiniteSlab f t) (ht : t < 1) :
    Integrable (transported (collisionRhs k f)) (slab t) ∧
      (∫ p, transported (collisionRhs k f) p ∂slab t) = 0 := by
  have hL (s : ℝ) (hs : s ∈ Icc 0 t) :=
    weighted_loss hf hf.1 (hf.nonneg s) (hi.slice s hs) hs.2 ht
  have hG (s : ℝ) (hs : s ∈ Icc 0 t) :=
    gain_balance hf (hs.2.trans_lt ht).ne (hL s hs).1
  have hB : IntegrableOn (fun s => coefficient R t * total f s) (Icc 0 t) :=
    hi.time.integrable.const_mul _
  have hLI := transported_integrable (sink_measurable k hf.1 hf.1)
    (fun s _ => sink_nonneg k (hf.nonneg s) (hf.nonneg s)) hB hL
  have hGI := transported_integrable hf.gain_measurable
    (fun s _ => hf.gain_nonneg s) hB
    (fun s hs => ⟨(hG s hs).1, (hG s hs).2.le.trans (hL s hs).2⟩)
  have he : transported (collisionRhs k f) =
      transported (gain k f f) - transported (sink k f f) := by
    funext p
    simp only [Pi.sub_apply, transported, weighted, collisionRhs, sink, mul_sub]
  rw [he]
  refine ⟨hGI.sub hLI, ?_⟩
  rw [integral_sub' hGI hLI, transported_integral hGI, transported_integral hLI, sub_eq_zero]
  exact setIntegral_congr_fun measurableSet_Icc (fun s hs => (hG s hs).2)

/-- The mixed loss term is integrable on the slab. The estimate
places the energy weight only on the second gas and uses the velocity
envelope of the first. -/
theorem residual_bound (hf : GasBall k R f) (hb : BorelGas h)
    (hn : ∀ s ∈ Icc 0 t, ∀ x v, 0 ≤ h s x v) (hi : FiniteSlab h t)
    (ht : t ≤ T) (hT : T < 1) :
    Integrable (transported (sink k f h)) (slab t) ∧
      (∫ p, transported (sink k f h) p ∂slab t) ≤ coefficient R T * ∫ s in Icc 0 t, total h s := by
  have hL (s : ℝ) (hs : s ∈ Icc 0 t) :=
    weighted_loss hf hb (hn s hs) (hi.slice s hs) (hs.2.trans ht) hT
  have hB : IntegrableOn (fun s => coefficient R T * total h s) (Icc 0 t) :=
    hi.time.integrable.const_mul _
  have hLI := transported_integrable (sink_measurable k hf.1 hb)
    (fun s hs => sink_nonneg k (hf.nonneg s) (hn s hs)) hB hL
  refine ⟨hLI, ?_⟩
  rw [transported_integral hLI, ← integral_const_mul]
  have hi' : IntegrableOn (total (sink k f h)) (Icc 0 t) := by
    refine hB.integrable.mono' (total_measurable
      (sink_measurable k hf.1 hb)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hn' : 0 ≤ total (sink k f h) s :=
      integral_nonneg fun z => weighted_nonneg (sink_nonneg k (hf.nonneg s) (hn s hs)) z
    rw [Real.norm_eq_abs, abs_of_nonneg hn']
    exact (hL s hs).2
  exact setIntegral_mono_on hi' hB measurableSet_Icc fun s hs => (hL s hs).2

end BoltzmannBlowup.Comparison
