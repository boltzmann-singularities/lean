module

public import BoltzmannBlowup.Fluid.LerayMicro.DefectFibre
public import BoltzmannBlowup.Fluid.LerayMicro.Budget

/-!
# Measurability and integrability of the conservation defect

In Remark 4 (`sec:conclude`) no regularity of the renormalised
solution in time is needed for integrating the defect estimate.
All the estimates are unchanged after measurable extension from a
bounded time slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

variable {W : Vel → ℝ} {K ε a C U R : ℝ} {F : Gas} {G : ℕ → Gas} {e : ℕ → ℝ}

/-- On a jointly measurable gas, the collision-pair integrand of the
defect is jointly measurable. -/
theorem pair_meas (hw : Measurable W) (hf : Measurable (field F)) (ε : ℝ) :
    Measurable (fun p : ST × LerayEntropy.Pair => pair W ε F p.1 p.2) := by
  have hm (f : LerayEntropy.Pair → Vel) (hh : Measurable f) :
      Measurable (fun p : ST × LerayEntropy.Pair => F p.1.1 p.1.2 (f p.2)) :=
    hf.comp (measurable_fst.prodMk (hh.comp measurable_snd))
  have hv := hm _ before_preserving.measurable.fst
  have hs := hm _ before_preserving.measurable.snd
  have ha := hm _ after_preserving.measurable.fst
  have hb := hm _ after_preserving.measurable.snd
  have hg : Measurable gamma := by unfold gamma; fun_prop
  have hi : Measurable (fun p : ST × LerayEntropy.Pair => M p.2.1) :=
    continuous_M.measurable.comp measurable_snd.fst
  have ht : Measurable (fun p : ST × LerayEntropy.Pair => W p.2.1 * cutoff ε p.2.1) :=
    (hw.mul (cutoff_smooth ε).continuous.measurable).comp measurable_snd.fst
  exact (((hg.comp (hv.div hi)).mul ((ha.mul hb).sub (hv.mul hs))).mul ht).div_const _

/-- Production of the unextended physical density on a bounded box. -/
theorem production_box (h : LerayEntropy.Family e G C) (hU : 0 ≤ U) (R : ℝ) (n : ℕ) :
    Integrable (production (e n) (G n)) (box U R) ∧
    (∫ z, production (e n) (G n) z ∂box U R) ≤ C := by
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hs := (data h n hU).production_int
  have he : production (e n) (extend U (G n)) =ᵐ[box U R] production (e n) (G n) := by
    have ht : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht] with z hz
    simp only [production,collisionMass,rate,extend_eq _ hz]
  exact ⟨(hs.1.mono_measure hl).congr he,(integral_congr_ae he).symm.trans_le
    ((integral_mono_measure hl (ae_of_all _ (production_nonneg _ _)) hs.1).trans hs.2)⟩

/-- A measurable representative of the defect and a pointwise upper
bound on almost every fibre of a fixed box. -/
theorem source_ae (h : LerayEntropy.Family e G C) (hU : 0 < U) (hR : 0 < R)
    (hw : W = energy ∨ ∃ j, W = coord j)
    (hd : ∀ s ≥ 0, observable s ^ 2 ≤ K * min 1 ((Real.sqrt s - 1)^2))
    (ha : 0 < a) (n : ℕ) :
    AEStronglyMeasurable (Dynamic.defect (e n) (G n) W) (box U R) ∧
    ∀ᵐ z ∂box U R, |Dynamic.defect (e n) (G n) W z| ≤
      (coefficient (e n)+a) * production (e n) (G n) z +
        a⁻¹ * budget K W (e n) (G n) z := by
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hi := ae_mono hl (fibre_ae h n hU.le)
  have hj := remainder_ae h hU hR (mode hw).growth n
  constructor
  · have hm := pair_meas (mode hw).growth.1.continuous.measurable
      (extend_meas (h.solution n U hU.le)) (e n)
    refine (hm.stronglyMeasurable.integral_prod_right' (ν := collisionVolume)).aestronglyMeasurable.congr ?_
    have ht : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht,hi,hj] with z hz hf hr
    refine Eq.trans ?_ (pair_integral hf (fibre_bound hw hf hd hr ha).1)
    simp only [pair,extend_eq _ hz]
  · filter_upwards [hi,hj] with z hf hr
    exact (fibre_bound hw hf hd hr ha).2

/-- Integrated defect estimate, with a fixed positive Young parameter. -/
theorem source_bound (h : LerayEntropy.Family e G C) (hU : 0 < U) (hR : 0 < R)
    (hw : W = energy ∨ ∃ j, W = coord j)
    (hd : ∀ s ≥ 0, observable s ^ 2 ≤ K * min 1 ((Real.sqrt s - 1)^2))
    (ha : 0 < a) (n : ℕ) :
    Integrable (Dynamic.defect (e n) (G n) W) (box U R) ∧
    (∫ z, |Dynamic.defect (e n) (G n) W z| ∂box U R) ≤
      (coefficient (e n)+a)*C +
        a⁻¹ * (∫ z, budget K W (e n) (G n) z ∂box U R) := by
  have he := production_box h hU.le R n
  have hp := he.1.const_mul (coefficient (e n)+a)
  have hb := ((budget_small h hU hR (mode hw).growth K).int n).const_mul a⁻¹
  obtain ⟨hm,ht⟩ := source_ae h hU hR hw hd ha n
  have hi : Integrable (Dynamic.defect (e n) (G n) W) (box U R) := by
    refine (hp.add hb).mono' hm ?_
    filter_upwards [ht] with z hz
    rwa [Real.norm_eq_abs]
  refine ⟨hi,(integral_mono_ae hi.abs (hp.add hb) ht).trans ?_⟩
  rw [integral_add' hp hb,integral_const_mul,integral_const_mul]
  have hn := h.positive n
  exact add_le_add (mul_le_mul_of_nonneg_left he.2 (by unfold coefficient; positivity)) le_rfl

end BoltzmannBlowup.Fluid.LerayMicro.Source
