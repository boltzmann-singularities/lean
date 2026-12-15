module

public import BoltzmannBlowup.Fluid.CappedEntropy.Rate

/-!
# Renormalisation along capped trajectories

Section `sec:conclude`, Remark 4. The cap has no derivatives in the
chain rule. The argument works for the normalisers of GSR as well as
the identity, which is used below to derive the local mass law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Renormalized

namespace Solution

variable {ε n U t : ℝ} {f : Vel → Vel → ℝ} {F : Gas} {Γ γ : ℝ → ℝ}

/-- Continuous functions of the density relative to equilibrium. -/
theorem ratio_continuous (h : Solution ε n f F) (U : ℝ) (hg : ContinuousOn Γ (Ici 0)) :
    ContinuousOn (fun p : ℝ × Phase => Γ (F p.1 p.2.1 p.2.2 / M p.2.2))
      (Icc 0 U ×ˢ univ) := by
  have hh : Mild.Joint (Icc 0 U) F := h.joint.mono Icc_subset_Ici_self
  have hm : Continuous (fun p : ℝ × Phase => M p.2.2) := continuous_M.comp continuous_snd.snd
  exact hg.comp (ContinuousOn.div hh hm.continuousOn (fun _ _ => (M_pos _).ne'))
    (fun _ hp => (div_pos (h.positive _ hp.1.1 _ _) (M_pos _)).le)

/-- The normalised density is jointly continuous. -/
theorem normalized_continuous (h : Solution ε n f F) (U : ℝ) (hn : Bounded Γ γ) :
    ContinuousOn (Function.uncurry (normalized Γ F)) (Icc 0 U ×ˢ univ) :=
  (continuous_M.comp continuous_snd.snd).continuousOn.mul (h.ratio_continuous U hn.value)

/-- The capped normalised source is jointly continuous. -/
theorem normalizedSource_continuous (h : Solution ε n f F) (hU : 0 ≤ U) (hn : Bounded Γ γ) :
    ContinuousOn (Function.uncurry (normalizedSource n γ F)) (Icc 0 U ×ˢ univ) :=
  (h.factor_joint U).mul ((h.ratio_continuous U hn.continuous).mul (h.collision_joint hU))

/-- The normalised signed source is absolutely integrable even without
localising in phase space, for any function of bounded derivative. -/
theorem boundedSource_integrable (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    (hn : Bounded Γ γ) :
    Integrable (Function.uncurry (normalizedSource n γ F)) (Renormalized.slab 0 U) := by
  obtain ⟨C,hC,hc⟩ := hn.bound
  refine ((h.weighted_source hf hU).const_mul C).mono'
    (continuous_meas (h.normalizedSource_continuous hU hn)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with p hp
  obtain ⟨h₁,h₂⟩ := h.factor_bounds hp.1 p.2.1
  rw [Function.uncurry,normalizedSource,Real.norm_eq_abs,abs_mul,abs_of_pos h₁]
  refine (mul_le_of_le_one_left (abs_nonneg _) h₂).trans ?_
  rw [Renormalized.source,abs_mul]
  exact mul_le_mul (hc _ (div_pos (h.positive _ hp.1 _ _) (M_pos _)).le)
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (Moments.bracket_one _) zero_le_two))
    (abs_nonneg _) hC

/-- Integrability for the GSR normalisation on each finite slab. -/
theorem normalizedSource_integrable (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    (hn : Normalizer Γ γ) :
    Integrable (Function.uncurry (normalizedSource n γ F)) (Renormalized.slab 0 U) :=
  h.boundedSource_integrable hf hU hn.bounded

/-- First derivative of the normalised density on the whole trajectory. -/
theorem normalized_derivative (h : Solution ε n f F) (hn : Bounded Γ γ)
    (z : Phase) (ht : t ∈ Icc 0 U) :
    HasDerivWithinAt (fun s => normalized Γ F s (Renormalized.flight ε s z))
      ((ε^2)⁻¹ * normalizedSource n γ F t (Renormalized.flight ε t z)) (Icc 0 U) t := by
  have hd := ((h.flow t ht.1 z.1 z.2).mono (show Icc 0 U ⊆ Ici 0
    from Icc_subset_Ici_self)).div_const (M z.2)
  have hp : MapsTo (fun s => F s (freeX ε s z.1 z.2) z.2 / M z.2) (Icc 0 U) (Ici 0) :=
    fun _ hs => (div_pos (h.positive _ hs.1 _ _) (M_pos _)).le
  have hc := ((hn.derivative _ (hp ht)).comp t hd hp).const_mul (M z.2)
  convert hc using 1
  · rfl
  · have hm := M_pos z.2
    simp only [normalizedSource,Renormalized.source,Capped.source,Renormalized.flight]
    field_simp

end Solution
end BoltzmannBlowup.Fluid.Capped
