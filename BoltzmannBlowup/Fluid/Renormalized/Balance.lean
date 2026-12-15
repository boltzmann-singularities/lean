module

public import BoltzmannBlowup.Fluid.Renormalized.Intervals

/-!
# Pasting weak balances with an almost everywhere common trace

The weak identities in Remark 4, `sec:conclude`, have an integral
boundary term at the joining time. In `Balance.glue` these terms
cancel under equality almost everywhere in phase space. The two
source representatives at that time may be unrelated.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {S T U V : ℝ} {R R' R'' W W' W'' : ℝ → Phase → ℝ}

namespace Balance

/-- Restrict a weak identity to a smaller closed time interval. -/
theorem mono (h : Balance S U R W) (h₁ : S ≤ T) (h₂ : V ≤ U) :
    Balance T V R W := by
  have hs := Icc_subset_Icc h₁ h₂
  exact ⟨fun t ht => h.boundary t (hs ht),
    h.rate.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hs) le_rfl),
    fun a ha b hb => h.identity a (hs ha) b (hs hb)⟩

/-- The spatial integral of a spacetime integrable rate is time integrable. -/
theorem rate_int (h : Balance S U R W) :
    IntegrableOn (fun s => ∫ z, W s z ∂volume.prod volume) (Icc S U) :=
  h.rate.integral_prod_left

/-- To obtain every subinterval identity it suffices to start at the
common left endpoint. -/
theorem of_start (hr : ∀ s ∈ Icc S U, Integrable (R s) (volume.prod volume))
    (hw : Integrable (Function.uncurry W) (slab S U))
    (he : ∀ b ∈ Icc S U,
      (∫ z, R b z ∂volume.prod volume) - (∫ z, R S z ∂volume.prod volume) =
        ∫ s in Icc S b, ∫ z, W s z ∂volume.prod volume) :
    Balance S U R W := by
  refine ⟨hr,hw,fun a ha b hb hab => ?_⟩
  have hi : IntegrableOn (fun s => ∫ z, W s z ∂volume.prod volume) (Icc S b) :=
    hw.integral_prod_left.mono_measure
      (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl hb.2))
  have h := he b hb
  rw [adjacent ha.1 hab hi, ← he a ha] at h
  linarith only [h]

/-- Replace both integrands on the slab without imposing any equality
outside that interval. -/
theorem congr (h : Balance S U R W)
    (hr : ∀ t ∈ Icc S U, R' t = R t) (hw : ∀ t ∈ Icc S U, W' t = W t) :
    Balance S U R' W' := by
  refine ⟨fun t ht => by rw [hr t ht]; exact h.boundary t ht, h.rate.congr ?_, ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with p hp
    exact congrFun (hw _ hp).symm p.2
  · intro a ha b hb hab
    rw [hr a ha, hr b hb, h.identity a ha b hb hab]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [hw s (Icc_subset_Icc ha.1 hb.2 hs)]

/-- Gluing two weak balances. The only trace assumption concerns
the boundary integrand at the joining time. -/
theorem glue (h₁ : S ≤ T) (h₂ : T ≤ U) (hf : Balance S T R W)
    (hg : Balance T U R' W') (hr : Split T R R' R'') (hw : Split T W W' W'')
    (he : R T =ᵐ[volume.prod volume] R' T) : Balance S U R'' W'' := by
  have hr' := hr.point (p := fun r => Integrable r (volume.prod volume)) hf.boundary hg.boundary
  have hw' := hw.integrable_prod h₁ h₂ hf.rate hg.rate
  refine of_start hr' hw' (fun b hb => ?_)
  have hm := hw.map (fun _ w => ∫ z, w z ∂volume.prod volume)
  rcases le_or_gt b T with h | h
  · rw [hr.left S h₁, hr.left b h, integral_congr_ae (hm.ae_left h S)]
    exact hf.identity S ⟨le_rfl,h₁⟩ b ⟨hb.1,h⟩ hb.1
  · have hi := hg.rate_int.mono_set (Icc_subset_Icc (le_refl T) hb.2)
    rw [hr.left S h₁, hr.right b h, hm.integral h₁ h.le hf.rate_int hi,
      ← hf.identity S ⟨le_rfl,h₁⟩ T ⟨h₁,le_rfl⟩ h₁,
      ← hg.identity T ⟨le_rfl,h₂⟩ b ⟨h.le,hb.2⟩ h.le, integral_congr_ae he]
    ring

end Balance

end BoltzmannBlowup.Fluid.Renormalized
