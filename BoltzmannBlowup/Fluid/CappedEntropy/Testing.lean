module

public import BoltzmannBlowup.Fluid.CappedEntropy.Normalizer

/-!
# Tested estimates for the capped approximation

The tests for the kinetic law and local mass law in Remark 4
(`sec:conclude`) have common growth bounds in velocity. On the support
of a spatial test we add back exactly the localised equilibrium, so that
the two moments of the fluctuation suffice for both balances.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Renormalized

namespace Solution

variable {ε n U t : ℝ} {f : Vel → Vel → ℝ} {F : Gas}
  {Γ γ : ℝ → ℝ} {p q : ℝ → Phase → ℝ}

/-- A bound for a normalised density times either part of a probe.
The majorant only includes the equilibrium over a compact spatial set. -/
theorem probe_bound (h : Solution ε n f F) (hn : Bounded Γ γ) (hp : Probe ε p q) :
    ∃ A : ℝ, ∃ K : Set Vel, IsCompact K ∧ ∀ t ≥ 0, ∀ z,
      ‖normalized Γ F t z * p t z‖ ≤ A * majorant K (F t) z ∧
      ‖normalized Γ F t z * q t z‖ ≤ A * majorant K (F t) z := by
  obtain ⟨C,hC,K,hK,hb⟩ := hp.bound
  obtain ⟨D,hD,hd⟩ := hn.growth
  refine ⟨D*C,K,hK,fun t ht z => ?_⟩
  obtain ⟨hi,hj,hz⟩ := hb t z
  have hf := (h.positive t ht z.1 z.2).le
  have ha (r : ℝ) (hr : |r| ≤ C * bracket z.2) (hs : z.1 ∉ K → r = 0) :
      ‖normalized Γ F t z * r‖ ≤ D*C * majorant K (F t) z := by
    by_cases hk : z.1 ∈ K
    · rw [Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul (hd _ _ hf) hr (abs_nonneg _) (mul_nonneg hD
        (add_nonneg hf (M_pos z.2).le))).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (majorant_dom hk hf) (mul_nonneg hD hC)
    · rw [hs hk,mul_zero,norm_zero]
      exact mul_nonneg (mul_nonneg hD hC) (majorant_nonneg _ _ _)
  exact ⟨ha _ (hi.trans (le_mul_of_one_le_right hC (Moments.bracket_one _)))
    (fun hk => (hz hk).1),ha _ hj (fun hk => (hz hk).2)⟩

/-- Absolute integrability of all boundary terms and the transport part
of the right hand side. -/
theorem probe_integrable (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    (hn : Bounded Γ γ) (hp : Probe ε p q) :
    (∀ t ∈ Icc 0 U, Integrable (fun z => normalized Γ F t z * p t z) (volume.prod volume)) ∧
    Integrable (fun z : ℝ × Phase => normalized Γ F z.1 z.2 * q z.1 z.2)
      (Renormalized.slab 0 U) := by
  obtain ⟨A,K,hK,hb⟩ := h.probe_bound hn hp
  have hc := h.normalized_continuous U hn
  have hi := localized_equilibrium hK
  constructor
  · intro t ht
    obtain ⟨_,hd⟩ := h.deviation hf hU
    have hj : Integrable (majorant K (F t)) (volume.prod volume) :=
      (hd t ht).integrable.add hi
    have he := (hc.mul hp.continuous.continuousOn).comp_continuous
      (f := fun z => (t,z)) (by fun_prop) (fun _ => ⟨ht,trivial⟩)
    exact (hj.const_mul A).mono' he.aestronglyMeasurable
      (ae_of_all _ fun z => (hb _ ht.1 z).1)
  · have hj : Integrable (fun z : ℝ × Phase => majorant K (F z.1) z.2)
        (Renormalized.slab 0 U) :=
      (h.deviation_integrable hf hU).add (hi.comp_snd (volume.restrict (Icc 0 U)))
    refine (hj.const_mul A).mono' (continuous_meas (hc.mul hp.derivative_cont.continuousOn)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    exact (hb _ hz.1 z.2).2

/-- Absolute integrability of the tested collision source. -/
theorem probe_source (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    (hn : Bounded Γ γ) (hp : Probe ε p q) :
    Integrable (fun z : ℝ × Phase => (ε^2)⁻¹ * normalizedSource n γ F z.1 z.2 * p z.1 z.2)
      (Renormalized.slab 0 U) := by
  obtain ⟨C,_,_,_,hb⟩ := hp.bound
  exact ((h.boundedSource_integrable hf hU hn).const_mul (ε^2)⁻¹).mul_bdd (c := C)
    hp.continuous.aestronglyMeasurable (ae_of_all _ fun _ => (hb _ _).1)

/-- Exact balance between arbitrary endpoints, allowing any bounded
derivative normalisation and either class of probes. -/
theorem balance (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    (hn : Bounded Γ γ) (hp : Probe ε p q) :
    Balance 0 U (fun t z => normalized Γ F t z * p t z)
      (fun t z => normalized Γ F t z * q t z + (ε^2)⁻¹ * normalizedSource n γ F t z * p t z) := by
  obtain ⟨hr,hw⟩ := h.probe_integrable hf hU hn hp
  have hc := h.normalized_continuous U hn
  have hd := (h.normalizedSource_continuous hU hn).const_mul (ε^2)⁻¹
  refine Balance.of_flight (T := 0) (ε := ε) le_rfl hU hr (hw.add (h.probe_source hf hU hn hp))
    (fun z => on_flight (hc.mul hp.continuous.continuousOn) ε z)
    (fun z => ?_) (fun z t ht => ?_)
  · exact (on_flight ((hc.mul hp.derivative_cont.continuousOn).add
      (hd.mul hp.continuous.continuousOn)) ε z).integrableOn_Icc
  · have hb := (h.normalized_derivative hn z ht.1).mul (hp.derivative t z).hasDerivWithinAt
    rwa [add_comm] at hb

end Solution
end BoltzmannBlowup.Fluid.Capped
