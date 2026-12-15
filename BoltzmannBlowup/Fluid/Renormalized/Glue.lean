module

public import BoltzmannBlowup.Fluid.Renormalized.Boundary

/-!
# Gluing renormalised solutions at an almost everywhere common trace

The gluing statement of Remark 4, `sec:conclude`, is formalised
as `glue` on finite intervals and `glue_global` on the future
half-line. The later solution may use any representative of the
initial trace. We keep the earlier solution unchanged at every point
through the joining time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε S T U : ℝ} {F G H : Gas}

/-- The earlier representative is kept on the joining slice. -/
def join (T : ℝ) (F G : Gas) : Gas := fun t => if t ≤ T then F t else G t

/-- The piecewise representative agrees with the appropriate gas. -/
theorem split_join (T : ℝ) (F G : Gas) : Split T F G (join T F G) :=
  ⟨fun _ ht => ite_eq_left ht, fun _ ht => ite_eq_right (not_le.mpr ht)⟩

/-- The renormalised source is computed from the gas on just one time slice. -/
theorem Split.source (h : Split T F G H) (γ : ℝ → ℝ) :
    Split T (source γ F) (source γ G) (source γ H) :=
  h.map fun _ f (z : Phase) => γ (f z.1 z.2 / M z.2) * Q (f z.1) (f z.1) z.2

/-- A single tested kinetic equation glues at the common trace. -/
theorem Kinetic.glue {Γ γ : ℝ → ℝ} {φ : ℝ × Phase → ℝ}
    (h₁ : S ≤ T) (h₂ : T ≤ U) (hf : Kinetic ε S T Γ γ F φ)
    (hg : Kinetic ε T U Γ γ G φ) (h : Split T F G H) (he : Agree (F T) (G T)) :
    Kinetic ε S U Γ γ H φ := by
  have hr := h.map (fun t f (z : Phase) => M z.2 * Γ (f z.1 z.2 / M z.2) * φ (t,z))
  have hw := h.map (fun t f (z : Phase) =>
    M z.2 * Γ (f z.1 z.2 / M z.2) * transport ε φ t z +
      (ε^2)⁻¹ * (γ (f z.1 z.2 / M z.2) * Q (f z.1) (f z.1) z.2) * φ (t,z))
  refine Balance.glue h₁ h₂ hf hg hr hw ?_
  filter_upwards [he] with z hz
  simp only [normalized, hz]

/-- A single tested mass equation glues at the common trace. -/
theorem Mass.glue {ψ : ℝ × Vel → ℝ} (h₁ : S ≤ T) (h₂ : T ≤ U)
    (hf : Mass ε S T F ψ) (hg : Mass ε T U G ψ) (h : Split T F G H)
    (he : Agree (F T) (G T)) : Mass ε S U H ψ := by
  refine Balance.glue h₁ h₂ hf hg
    (h.map fun t f (z : Phase) => f z.1 z.2 * ψ (t,z.1))
    (h.map fun t f (z : Phase) => f z.1 z.2 * drift ε ψ t z) ?_
  filter_upwards [he] with z hz
  rw [hz]

/-- Restriction to an earlier endpoint, retaining the starting time
in the entropy inequality. -/
theorem mono (h : Renormalized ε S U F) (h₁ : S ≤ T) (h₂ : T ≤ U) :
    Renormalized ε S T F := by
  have hs := Icc_subset_Icc (le_refl S) h₂
  obtain ⟨R,hm,he⟩ := h.joint
  refine ⟨h.knudsen, h₁, ⟨R,hm,fun t ht => he t (hs ht)⟩,
    fun t ht => h.nonnegative t (hs ht), h.phase.mono h₂,
    fun t ht => h.collision t (hs ht), ?_, ?_, ?_, h.entropy_law.mono h₂⟩
  · exact fun Γ γ hn K hK => (h.source_integrable Γ γ hn K hK).mono_measure
      (Measure.prod_mono (Measure.restrict_mono_set _ hs) le_rfl)
  · exact fun Γ γ hn φ hφ => Balance.mono (h.kinetic Γ γ hn φ hφ) le_rfl h₂
  · exact fun ψ hψ => Balance.mono (h.mass ψ hψ) le_rfl h₂

/-- Concatenate two renormalised solutions on adjoining closed intervals. -/
theorem glue (hF : Renormalized ε S T F) (hG : Renormalized ε T U G)
    (he : Agree (F T) (G T)) : Renormalized ε S U (join T F G) := by
  have h₁ := hF.ordered
  have h₂ := hG.ordered
  have h := split_join T F G
  refine ⟨hF.knudsen, h₁.trans h₂, ?_, ?_, hF.phase.glue h₁ h₂ hG.phase h he, ?_, ?_,
    fun Γ γ hn φ hφ => (hF.kinetic Γ γ hn φ hφ).glue h₁ h₂ (hG.kinetic Γ γ hn φ hφ) h he,
    fun ψ hψ => (hF.mass ψ hψ).glue h₁ h₂ (hG.mass ψ hψ) h he,
    hF.entropy_law.glue h₁ h₂ hG.entropy_law h he⟩
  · obtain ⟨X,hX,hx⟩ := hF.joint
    obtain ⟨Y,hY,hy⟩ := hG.joint
    refine ⟨join T X Y, ?_, fun t ht => ?_⟩
    · have hm : MeasurableSet {p : ℝ × Phase | p.1 ≤ T} :=
        measurableSet_le measurable_fst measurable_const
      simpa only [join, ite_apply] using Measurable.ite hm hX hY
    · rcases le_or_gt t T with h' | h'
      · rw [(split_join _ _ _).left t h', h.left t h']
        exact hx _ ⟨ht.1,h'⟩
      · rw [(split_join _ _ _).right t h', h.right t h']
        exact hy _ ⟨h'.le,ht.2⟩
  · exact h.point (p := fun f => ∀ᵐ z ∂volume.prod volume, 0 ≤ f z.1 z.2)
      hF.nonnegative hG.nonnegative
  · exact h.point (p := fun f => ∀ᵐ x, Integrable (f x) ∧
      ∀ᵐ v, Integrable (QplusTerm (f x) (f x) v) collisionMeasure) hF.collision hG.collision
  · exact fun Γ γ hn K hK => (h.source γ).integrable_prod h₁ h₂
      (hF.source_integrable Γ γ hn K hK) (hG.source_integrable Γ γ hn K hK)

/-- Gluing with a future global solution leaves the given solution intact
on its entire initial slab and gives a global renormalised solution. -/
theorem glue_global (hF : Renormalized ε S T F) (hG : Global ε T G)
    (he : Agree (F T) (G T)) : Global ε S (join T F G) := by
  intro U hU
  exact (hF.glue (hG (max T U) (le_max_left _ _)) he).mono hU (le_max_right _ _)

end BoltzmannBlowup.Fluid.Renormalized
