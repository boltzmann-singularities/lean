module

public import BoltzmannBlowup.Fluid.Renormalized.Balance

/-!
# Continuity and entropy at the joining time

In Remark 4, `sec:conclude`, phase norm continuity and the entropy
inequality must also cross the common boundary. The proofs of
`Local.glue` and `Entropy.glue` use almost everywhere agreement of
the two phase traces. No continuity of entropy for the future
solution is assumed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {S T U : ℝ} {F G H : Gas} {ε : ℝ}

/-- Equality of the two phase representatives outside a null set. -/
def Agree (f g : Vel → Vel → ℝ) :=
  ∀ᵐ z : Phase ∂volume.prod volume, f z.1 z.2 = g z.1 z.2

/-- The entropy is independent of the representative. -/
theorem Agree.entropy_eq {f g : Vel → Vel → ℝ} (h : Agree f g) :
    entropy f = entropy g :=
  integral_congr_ae (Eventually.mono h fun z hz => congrArg (entropyTerm z.2) hz)

/-- The glued solution agrees with the later piece almost everywhere
at every time in the second interval, including its left endpoint. -/
theorem Split.agree (h : Split T F G H) (he : Agree (F T) (G T))
    {s : ℝ} (hs : T ≤ s) : Agree (H s) (G s) := by
  rcases hs.eq_or_lt with rfl | h'
  · rwa [h.left _ le_rfl]
  · rw [h.right s h']
    exact ae_of_all _ fun _ => rfl

/-- Local integrability and phase norm continuity pass to a shorter slab. -/
theorem Local.mono (h : Local S U F) (hT : T ≤ U) : Local S T F := by
  have hs := Icc_subset_Icc (le_refl S) hT
  exact ⟨fun t ht => h.integrable t (hs ht), fun t ht K hK =>
    (h.continuous t (hs ht) K hK).mono_left (nhdsWithin_mono _ hs)⟩

/-- Concatenation in the local phase norm topology. -/
theorem Local.glue (h₁ : S ≤ T) (h₂ : T ≤ U) (hf : Local S T F) (hg : Local T U G)
    (h : Split T F G H) (he : Agree (F T) (G T)) : Local S U H := by
  refine ⟨h.point (p := fun f => ∀ K : Set Phase, IsCompact K →
    IntegrableOn (Function.uncurry f) K (volume.prod volume)) hf.integrable hg.integrable,?_⟩
  intro t _ K hK
  rw [← Icc_union_Icc_eq_Icc h₁ h₂, nhdsWithin_union, tendsto_sup]
  constructor
  · by_cases ht : t ∈ Icc S T
    · refine (hf.continuous t ht K hK).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [h.left s hs.2, h.left t ht.2]
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
      exact tendsto_bot
  · by_cases ht : t ∈ Icc T U
    · refine (hg.continuous t ht K hK).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine integral_congr_ae (ae_mono Measure.restrict_le_self ?_)
      filter_upwards [h.agree he hs.1,h.agree he ht.1] with z hz ht'
      rw [hz,ht']
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
      exact tendsto_bot

/-- The entropy inequality can be restricted without changing its initial time. -/
theorem Entropy.mono (h : Entropy ε S U F) (hT : T ≤ U) : Entropy ε S T F := by
  have hs := Icc_subset_Icc (le_refl S) hT
  have hm := Measure.restrict_mono_set volume hs
  exact ⟨fun t ht => h.finite t (hs ht), ae_mono hm h.pairs, ae_mono hm h.production,
    h.dissipation.mono_set hs, fun t ht => h.inequality t (hs ht)⟩

/-- The time-integrated dissipation is additive and the entropy
inequalities concatenate at the common trace. -/
theorem Entropy.glue (h₁ : S ≤ T) (h₂ : T ≤ U)
    (hf : Entropy ε S T F) (hg : Entropy ε T U G)
    (h : Split T F G H) (he : Agree (F T) (G T)) : Entropy ε S U H := by
  have hd := h.map (fun _ f => Moments.dissipation f)
  refine ⟨h.point (p := fun f => Integrable (fun z : Phase => entropyTerm z.2 (f z.1 z.2))
      (volume.prod volume)) hf.finite hg.finite,
    h.ae h₁ h₂ (p := fun f => ∀ᵐ z ∂volume.prod (volume.prod collisionMeasure),
      FinitePair (f z.1) z.2) hf.pairs hg.pairs,
    h.ae h₁ h₂ (p := fun f => Integrable (fun z : Vel × Vel × CollisionSpace =>
      Moments.production (f z.1) z.2) (volume.prod (volume.prod collisionMeasure)))
      hf.production hg.production, hd.integrable h₁ h₂ hf.dissipation hg.dissipation, ?_⟩
  intro t ht
  rcases le_or_gt t T with h' | h'
  · rw [h.left S h₁, h.left t h', integral_congr_ae (hd.ae_left h' S)]
    exact hf.inequality t ⟨ht.1,h'⟩
  · have hi := hg.dissipation.mono_set (Icc_subset_Icc (le_refl T) ht.2)
    rw [h.left S h₁, h.right t h', hd.integral h₁ h'.le hf.dissipation hi, mul_add]
    linarith only [hf.inequality T ⟨h₁,le_rfl⟩, hg.inequality t ⟨h'.le,ht.2⟩, he.entropy_eq]

end BoltzmannBlowup.Fluid.Renormalized
