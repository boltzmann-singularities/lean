module

public import BoltzmannBlowup.Fluid.LerayFlight.Tubes
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Characteristic identity for each pair of times

For the uniform transport estimate of Remark 4 (`sec:conclude`), a weak
renormalised solution suffices. Testing against a translated smooth
phase function and using distributional uniqueness gives the
characteristic identity for almost every initial phase point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Renormalized (normalized source slab Normalizer transport)
local notation "flow" => Renormalized.flight

variable {ε W t b : ℝ} {F : Gas} {Γ γ : ℝ → ℝ}

private theorem balance_test {R V : ℝ → Phase → ℝ} (h : Renormalized.Balance 0 W R V)
    (ε : ℝ) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W) (htb : t ≤ b) :
    (∫ z, R b (flow ε (b-t) z) - R t (flow ε (t-t) z) ∂volume.prod volume) =
      ∫ z, (∫ r in Icc t b, V r (flow ε (r-t) z)) ∂volume.prod volume := by
  have hi := (tube_preserving ε t (volume.restrict (Icc t b))).integrable_comp_of_integrable
    (h.rate.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _
      (Icc_subset_Icc ht.1 hb.2)) le_rfl))
  have he : Integrable (fun p : ℝ × Phase => V p.1 (flow ε (p.1-t) p.2)) (slab t b) := hi
  have hR (s : ℝ) : (∫ z, R s (flow ε (s-t) z) ∂volume.prod volume) = ∫ z, R s z ∂volume.prod volume :=
    integral_flight_shear ((s-t)/ε) (R s)
  have hV (s : ℝ) : (∫ z, V s (flow ε (s-t) z) ∂volume.prod volume) = ∫ z, V s z ∂volume.prod volume :=
    integral_flight_shear ((s-t)/ε) (V s)
  have h₁ : Integrable (fun z => R b (flow ε (b-t) z)) (volume.prod volume) :=
    (preserve ε _).integrable_comp_of_integrable (h.boundary b hb)
  have h₂ : Integrable (fun z => R t (flow ε (t-t) z)) (volume.prod volume) :=
    (preserve ε _).integrable_comp_of_integrable (h.boundary t ht)
  rw [integral_sub h₁ h₂,hR,hR,h.identity t ht b hb htb,← integral_prod_symm _ he,
    integral_prod _ he]
  exact integral_congr_ae (ae_of_all _ fun r => (hV r).symm)

private theorem kinetic_test (h : Renormalized ε 0 W F) (hn : Normalizer Γ γ)
    (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W) (htb : t ≤ b)
    (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (∫ z, ψ z • (normalized Γ F b (flow ε (b-t) z) - normalized Γ F t z)
      ∂volume.prod volume) =
    ∫ z, ψ z • (∫ r in Icc t b, (ε^2)⁻¹ *
      source γ F r (flow ε (r-t) z)) ∂volume.prod volume := by
  obtain ⟨φ,hφ,hp⟩ := transported_test ε t h.ordered hψ hk
  let R := fun r z => normalized Γ F r z * φ (r,z)
  let V := fun r z => normalized Γ F r z * transport ε φ r z +
    (ε^2)⁻¹ * source γ F r z * φ (r,z)
  have hK : Renormalized.Balance 0 W R V := h.kinetic Γ γ hn φ hφ
  refine Eq.trans ?_ ((balance_test hK ε ht hb htb).trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have he := (hp t ht z).1
    simp only [sub_self,flight_zero] at he
    simp only [R,smul_eq_mul,(hp b hb z).1,sub_self,flight_zero,he]
    ring
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hu := Icc_subset_Icc ht.1 hb.2 hr
    simp only [V,(hp r hu (flow ε (r-t) z)).2,(hp r hu z).1,mul_zero,zero_add]
    ring

/-- A closed-interval weak kinetic law gives the pointwise characteristic
law at any prescribed pair of times, up to phase null sets. -/
theorem characteristic (h : Renormalized ε 0 W F) (hn : Normalizer Γ γ)
    (hm : Measurable Γ) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W) (htb : t ≤ b) :
    ∀ᵐ z ∂volume.prod volume, normalized Γ F b (flow ε (b-t) z) - normalized Γ F t z =
      ∫ r in Icc t b, (ε^2)⁻¹ * source γ F r (flow ε (r-t) z) := by
  have h₁ := shift_local (normalized_local h hn hm hb) ε (b-t)
  have h₂ := normalized_local h hn hm ht
  exact ae_eq_of_integral_contDiff_smul_eq (h₁.sub h₂) (source_local h hn ht hb)
    (kinetic_test h hn ht hb htb)

end BoltzmannBlowup.Fluid.LerayFlight
