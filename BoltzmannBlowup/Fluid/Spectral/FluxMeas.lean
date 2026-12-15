module

public import BoltzmannBlowup.Fluid.Spectral.Transport
public import BoltzmannBlowup.Fluid.LerayEntropy.DynamicBound

/-!
# Measurable representatives of the transport errors

For Remark 4 after `sec:conclude`, use the joint measurability
of the gas on a time slab for the velocity averages. In particular
`stress_error_meas` applies to representatives known to be jointly
measurable only after extension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging LerayEntropy LerayEntropy.Dynamic
open Energy (collisionVolume)

variable {U ε : ℝ} {F : Gas} {W : Vel → ℝ}

private theorem transported_meas (hm : Measurable (flatten F)) (ε : ℝ)
    (hw : Measurable W) (i : Fin 3) :
    Measurable (transport ε F W i) := by
  have hf : Measurable (field F) := hm.comp MeasurableEquiv.prodAssoc.measurable
  have hv : Measurable (fun p : ST × Vel => M p.2) :=
    continuous_M.measurable.comp measurable_snd
  have hk : Measurable (fun v : Vel => (v i * W v) * cutoff ε v) :=
    (((Expansion.temperate_coord i).1.continuous.measurable).mul hw).mul
      (cutoff_smooth ε).continuous.measurable
  have he := (hv.mul (beta_meas.comp (hf.div hv))).mul (hk.comp measurable_snd)
  exact he.stronglyMeasurable.integral_prod_right'.measurable.div_const _

private theorem weighted_meas (hm : Measurable (flatten F)) (ε : ℝ) (hw : Measurable W) :
    Measurable (fun z : ST => ∫ v, 2 * sqrtM v * fluct ε F z.1 z.2 v * W v) := by
  have hf : Measurable (field F) := hm.comp MeasurableEquiv.prodAssoc.measurable
  have hv : Measurable (fun p : ST × Vel => sqrtM p.2) :=
    continuous_sqrtM.measurable.comp measurable_snd
  have hh := (hf.sqrt.sub hv).div_const ε
  exact (((hv.const_mul 2).mul hh).mul (hw.comp measurable_snd)).stronglyMeasurable
    |>.integral_prod_right'.measurable

private theorem component_meas (hm : Measurable (flatten F)) (ε : ℝ) (i : Fin 3) :
    Measurable (fun z : ST => velocity (fluct ε F) z.1 z.2 i) :=
  weighted_meas hm ε (Expansion.temperate_coord i).1.continuous.measurable

private theorem stress_meas (hm : Measurable (flatten F)) (ε : ℝ) (i j : Fin 3) :
    Measurable (stressField (rate ε F) i j) := by
  have hh : Measurable (fun p : ST × LerayEntropy.Pair => rate ε F p.1.1 p.1.2 p.2) :=
    (rate_measurable ε hm).comp MeasurableEquiv.prodAssoc.measurable
  exact (hh.mul ((stress_jump_meas i j).comp measurable_snd)).stronglyMeasurable
    |>.integral_prod_right'.measurable

private theorem advective_meas (hm : Measurable (flatten F)) (ε : ℝ) (i j : Fin 3) :
    Measurable (advective (fluct ε F) i j) :=
  ((component_meas hm ε i).mul (component_meas hm ε j)).sub
    (((Finset.measurable_fun_sum _ (fun k _ =>
      (component_meas hm ε k).pow_const 2)).const_mul (delta i j)).div_const 3)

private theorem observable_ae (h : Renormalized ε 0 U F) (R : ℝ) {Φ : Gas → ST → ℝ}
    (hm : ∀ G, Measurable (flatten G) → Measurable (Φ G))
    (he : ∀ G z, G z.1 = F z.1 → Φ G z = Φ F z) :
    AEStronglyMeasurable (Φ F) (box U R) := by
  obtain ⟨G,hG,hg⟩ := h.joint
  refine (hm G hG).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz
  exact he G z (hg _ hz)

/-- Measurability of the advective stress on a box. -/
theorem advective_ae (h : Renormalized ε 0 U F) (R : ℝ) (i j : Fin 3) :
    AEStronglyMeasurable (advective (fluct ε F) i j) (box U R) := by
  refine observable_ae h R (Φ := fun G => advective (fluct ε G) i j)
    (fun _ hm => advective_meas hm ε i j) (fun G z he => ?_)
  simp only [advective,velocity_apply,momentum,fluct,he]

/-- Measurability of the error in the traceless stress relation. -/
theorem stress_error_meas (h : Renormalized ε 0 U F) (R : ℝ) (i j : Fin 3) :
    AEStronglyMeasurable (stressError ε F i j) (box U R) := by
  refine observable_ae h R (Φ := fun G => stressError ε G i j)
    (fun G hm => ?_) (fun G z he => ?_)
  · have ht (k l : Fin 3) : Measurable (transport ε G (coord l) k) :=
      transported_meas hm ε (Expansion.temperate_coord l).1.continuous.measurable k
    have hf : Measurable (momentumFlux ε G i j) := (ht i j).sub
      (((Finset.measurable_fun_sum _ (fun k _ => ht k k)).const_mul (delta i j)).div_const 3)
    exact (hf.sub (stress_meas hm ε i j)).sub (advective_meas hm ε i j)
  · simp only [stressError,momentumFlux,transport,Renormalized.normalized,stressField,
      flux,rate,advective,velocity_apply,momentum,fluct,he]

/-- Measurability of the acoustic momentum error. -/
theorem coord_error_meas (h : Renormalized ε 0 U F) (R : ℝ) (i j : Fin 3) :
    AEStronglyMeasurable (coordError ε F i j) (box U R) := by
  refine observable_ae h R (Φ := fun G => coordError ε G i j)
    (fun G hm => ?_) (fun G z he => ?_)
  · have ht : Measurable (transport ε G (coord j) i) :=
      transported_meas hm ε (Expansion.temperate_coord j).1.continuous.measurable i
    have hp : Measurable (fun z : ST => pressure (fluct ε G) z.1 z.2) :=
      weighted_meas hm ε (W := energy) (by unfold energy; fun_prop)
    exact ht.sub ((hp.const_mul (delta i j)).div_const ε)
  · simp only [coordError,transport,Renormalized.normalized,pressure,fluct,he]

/-- Measurability of the acoustic energy error. -/
theorem energy_error_meas (h : Renormalized ε 0 U F) (R : ℝ) (i : Fin 3) :
    AEStronglyMeasurable (energyError ε F i) (box U R) := by
  refine observable_ae h R (Φ := fun G => energyError ε G i)
    (fun G hm => ?_) (fun G z he => ?_)
  · have ht := transported_meas hm ε (W := energy) (by unfold energy; fun_prop) i
    exact ht.sub (((component_meas hm ε i).const_mul (5/3:ℝ)).div_const ε)
  · simp only [energyError,transport,Renormalized.normalized,velocity_apply,momentum,fluct,he]

end BoltzmannBlowup.Fluid.Spectral
