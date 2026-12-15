module

public import BoltzmannBlowup.Fluid.CappedEntropy.Production

/-!
# Exact entropy balance for the capped approximation

For Remark 4 (`sec:conclude`), the characteristic chain rule in the
approximate equation `eq:BE` gives the entropy identity at arbitrary
endpoints. The dissipation uses the cap evaluated separately at each
time and position.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Renormalized

namespace Solution

variable {ε n U t a b : ℝ} {f : Vel → Vel → ℝ} {F : Gas}

/-- Exact derivative of the entropy density along a free trajectory. -/
theorem entropy_derivative (h : Solution ε n f F) (z : Phase) (ht : t ∈ Icc 0 U) :
    HasDerivWithinAt (fun s => Moments.density (F s) (Renormalized.flight ε s z))
      ((ε^2)⁻¹ * entropyRate n F t (Renormalized.flight ε t z)) (Icc 0 U) t := by
  have hd := (h.flow t ht.1 z.1 z.2).mono (show Icc 0 U ⊆ Ici 0 from Icc_subset_Ici_self)
  have hp := h.positive t ht.1 (freeX ε t z.1 z.2) z.2
  have hh := (Moments.entropyTerm_deriv z.2 hp).comp_hasDerivWithinAt t hd
  convert hh using 1
  · rfl
  simp only [entropyRate,Moments.phaseRate,Moments.entropyRate,Renormalized.flight,Capped.source]
  ring

/-- The weak balance for the relative entropy density and the signed
entropy rate holds on every finite interval. -/
theorem entropy_balance (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    Balance 0 U (fun t => Moments.density (F t))
      (fun t z => (ε^2)⁻¹ * entropyRate n F t z) := by
  refine Balance.of_flight (ε := ε) (T := 0) le_rfl hU
    (fun _ ht => h.entropy_integrable hf ht.1) ((h.rate_spacetime hf hU).const_mul _)
    ?_ ?_ (fun z _ ht => h.entropy_derivative z ht.1)
  · intro z
    have hc := (h.joint.mono (show Icc 0 U ⊆ Ici 0 from Icc_subset_Ici_self)).line ε z.1 z.2
    have hl := on_flight (h.ratio_log U) ε z
    exact ((hc.mul hl).sub hc).add (continuousOn_const (c := M z.2))
  · intro z
    exact ((on_flight (h.rate_continuous hU) ε z).const_mul _).integrableOn_Icc

/-- Exact relative entropy identity on every closed subinterval of
the positive half-line. The production is nonnegative pointwise. -/
theorem entropy_interval (h : Solution ε n f F) (hf : Spatial f)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    entropy (F b) + (ε^2)⁻¹ * (∫ s in Icc a b, dissipation n F s) = entropy (F a) := by
  have hb := ha.trans hab
  have hh := (h.entropy_balance hf hb).identity a ⟨ha,hab⟩ b ⟨hb,le_rfl⟩ hab
  have he : (∫ s in Icc a b, ∫ z, (ε^2)⁻¹ * entropyRate n F s z ∂volume.prod volume) =
      -((ε^2)⁻¹ * ∫ s in Icc a b, dissipation n F s) := by
    simp only [integral_const_mul,← mul_neg,← integral_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [(h.production_formula hf (ha.trans hs.1)).2,neg_neg]
  change entropy (F b) - entropy (F a) = _ at hh
  rw [he] at hh
  linarith only [hh]

/-- Exact relative entropy identity with the prescribed initial data. -/
theorem entropy_identity (h : Solution ε n f F) (hf : Spatial f) (ht : 0 ≤ t) :
    entropy (F t) + (ε^2)⁻¹ * (∫ s in Icc 0 t, dissipation n F s) = entropy f := by
  rw [h.entropy_interval hf le_rfl ht,h.initial]

/-- The cap does not interfere with monotonicity of relative entropy. -/
theorem entropy_mono (h : Solution ε n f F) (hf : Spatial f)
    (ha : 0 ≤ a) (hab : a ≤ b) : entropy (F b) ≤ entropy (F a) := by
  have hi : 0 ≤ ∫ s in Icc a b, dissipation n F s :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      integral_nonneg (h.production_nonneg (ha.trans hs.1)))
  exact (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) hi)).trans_eq
    (h.entropy_interval hf ha hab)

end Solution
end BoltzmannBlowup.Fluid.Capped
