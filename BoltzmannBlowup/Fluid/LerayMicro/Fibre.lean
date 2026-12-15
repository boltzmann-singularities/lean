module

public import BoltzmannBlowup.Fluid.LerayMicro.Inputs
public import BoltzmannBlowup.Fluid.LerayEntropy.PairCost

/-!
# Velocity fibres of finite-entropy families

For the renormalised moment equations in Remark 4 (`sec:conclude`),
the square-root bounds on a slab give all the velocity integrals
needed at almost every point of space and time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {ε C U t : ℝ} {x : Vel} {G : ℕ → Gas} {F : Gas} {e : ℕ → ℝ}

/-- The entropy fluctuation bound implies integrability of the density. -/
theorem fibre_integrable (hε : 0 < ε) (hn : ∀ᵐ v, 0 ≤ F t x v)
    (hh : MemLp (fluct ε F t x) 2 volume) : Integrable (F t x) := by
  refine ((hh.const_mul ε).add Expansion.memLp_sqrtM).integrable_sq.congr ?_
  filter_upwards [hn] with v hv
  simp only [Pi.add_apply,fluct,mul_div_cancel₀ _ hε.ne',sub_add_cancel,Real.sq_sqrt hv]

/-- Finiteness of the gain on almost all velocity fibres. -/
theorem fibre_gain {f : Vel → ℝ} (hf : Integrable f) :
    ∀ᵐ v, Integrable (QplusTerm f f v) collisionMeasure :=
  (after_preserving.integrable_comp_of_integrable (hf.mul_prod hf)).prod_right_ae

/-- A single finite slab provides the hypotheses for all velocity
moment expansions, simultaneously at almost every point. -/
theorem fibre_ae (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    ∀ᵐ z ∂slab U, Leading.Fiber (e n) (G n) z.1 z.2 := by
  have hd := data h n hU
  have ht : ∀ᵐ z ∂slab U, z.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht,hd.control.fibres hU,Measure.ae_ae_of_ae_prod hd.nonnegative,
    hd.collision.1.prod_right_ae] with z hz hh hn hr
  let F := extend U (G n)
  have hm : Measurable (F z.1 z.2) := (extend_meas (h.solution n U hU)).comp
    (f := fun v => (z,v)) (measurable_const.prodMk measurable_id)
  have hme : Measurable (rate (e n) F z.1 z.2) :=
    (((hm.comp after_preserving.measurable.fst).mul
      (hm.comp after_preserving.measurable.snd)).sqrt.sub
      (((hm.comp before_preserving.measurable.fst).mul
      (hm.comp before_preserving.measurable.snd)).sqrt)).div_const _
  have hi := fibre_integrable hd.positive hn hh.memLp
  have ha := (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr hr
  have he : F z.1 = G n z.1 := extend_eq _ hz
  change ∀ᵐ v, 0 ≤ F z.1 z.2 v at hn
  have hp := hh.memLp
  have he₁ : fluct (e n) F z.1 z.2 = fluct (e n) (G n) z.1 z.2 := by
    funext v
    rw [fluct,fluct,he]
  have he₂ : rate (e n) F z.1 z.2 = rate (e n) (G n) z.1 z.2 := by
    funext v
    rw [rate,rate,he]
  refine ⟨hd.positive,?_,?_,?_,?_,?_,?_⟩
  · rw [← he]; exact hm
  · rw [← he]; exact hn
  · rw [← he]; exact hi
  · rw [← he]; exact fibre_gain hi
  · rw [← he₁]; exact hp
  · rw [← he₂]; exact ha

end BoltzmannBlowup.Fluid.LerayMicro
