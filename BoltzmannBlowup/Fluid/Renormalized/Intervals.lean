module

public import BoltzmannBlowup.Fluid.Renormalized.Basic

/-!
# Concatenating integrals on closed time intervals

For the continuation in Remark 4, `sec:conclude`, the common
endpoint is important in the boundary terms but is null for every
time integral. The main lemmas `Split.integrable_prod` and
`Split.integral` keep these two roles separate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {S T U a b : ℝ} {X Y : Type*}

/-- Lebesgue measure on adjacent closed intervals adds without a
contribution from the common endpoint. -/
theorem pieces (h₁ : S ≤ T) (h₂ : T ≤ U) :
    (volume : Measure ℝ).restrict (Icc S U) =
      volume.restrict (Icc S T) + volume.restrict (Icc T U) := by
  have hd : Disjoint (Icc S T) (Ioc T U) :=
    disjoint_left.mpr fun _ hs ht => (not_lt.mpr hs.2) ht.1
  rw [← Icc_union_Ioc_eq_Icc h₁ h₂, Measure.restrict_union hd measurableSet_Ioc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Split an integral of an integrable function at an intermediate time. -/
theorem adjacent {f : ℝ → ℝ} (h₁ : S ≤ T) (h₂ : T ≤ U) (hi : IntegrableOn f (Icc S U)) :
    (∫ s in Icc S U, f s) = (∫ s in Icc S T, f s) + ∫ s in Icc T U, f s := by
  rw [pieces h₁ h₂]
  exact integral_add_measure (hi.mono_set (Icc_subset_Icc le_rfl h₂))
    (hi.mono_set (Icc_subset_Icc h₁ le_rfl))

/-- A function agrees with the first piece through time T and with the
second piece after T. The two representatives need not agree at T. -/
structure Split (T : ℝ) (f g w : ℝ → X) : Prop where
  /-- Select the first representative on the common boundary. -/
  left : ∀ s ≤ T, w s = f s
  /-- The second representative is used strictly after the boundary. -/
  right : ∀ s > T, w s = g s

namespace Split

variable {f g w : ℝ → X}

/-- Composition with a function depending explicitly on time. -/
theorem map (h : Split T f g w) (u : ℝ → X → Y) :
    Split T (fun s => u s (f s)) (fun s => u s (g s)) (fun s => u s (w s)) :=
  ⟨fun s hs => congrArg (u s) (h.left s hs), fun s hs => congrArg (u s) (h.right s hs)⟩

/-- Almost everywhere agreement on a closed interval before the join. -/
theorem ae_left (h : Split T f g w) (hb : b ≤ T) (a : ℝ) :
    w =ᵐ[volume.restrict (Icc a b)] f :=
  (ae_restrict_mem measurableSet_Icc).mono fun s hs => h.left s (hs.2.trans hb)

/-- Almost everywhere agreement on a closed interval after the join. -/
theorem ae_right (h : Split T f g w) (ha : T ≤ a) (b : ℝ) :
    w =ᵐ[volume.restrict (Icc a b)] g := by
  have he : (volume : Measure ℝ).restrict (Ioc a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [← he]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => h.right s (ha.trans_lt hs.1)

/-- Concatenate a property holding almost everywhere on each interval. -/
theorem ae (h : Split T f g w) (h₁ : S ≤ T) (h₂ : T ≤ U) {p : X → Prop}
    (hf : ∀ᵐ s ∂volume.restrict (Icc S T), p (f s))
    (hg : ∀ᵐ s ∂volume.restrict (Icc T U), p (g s)) :
    ∀ᵐ s ∂volume.restrict (Icc S U), p (w s) := by
  rw [pieces h₁ h₂, ae_add_measure_iff]
  constructor
  · filter_upwards [h.ae_left le_rfl S, hf] with s he hs
    rwa [he]
  · filter_upwards [h.ae_right le_rfl U, hg] with s he hs
    rwa [he]

/-- Pointwise transfer of a property that holds on both closed slabs. -/
theorem point (h : Split T f g w) {p : X → Prop}
    (hf : ∀ t ∈ Icc S T, p (f t)) (hg : ∀ t ∈ Icc T U, p (g t)) :
    ∀ t ∈ Icc S U, p (w t) := by
  intro t ht
  rcases le_or_gt t T with h' | h'
  · rw [h.left t h']
    exact hf t ⟨ht.1,h'⟩
  · rw [h.right t h']
    exact hg t ⟨h'.le,ht.2⟩

/-- Concatenate integrability in time. -/
theorem integrable {f g w : ℝ → ℝ} (h : Split T f g w) (h₁ : S ≤ T) (h₂ : T ≤ U)
    (hf : IntegrableOn f (Icc S T)) (hg : IntegrableOn g (Icc T U)) :
    IntegrableOn w (Icc S U) := by
  rw [IntegrableOn, pieces h₁ h₂]
  exact (hf.congr (h.ae_left le_rfl S).symm).add_measure
    (hg.congr (h.ae_right le_rfl U).symm)

/-- Concatenate absolute integrability on spacetime. -/
theorem integrable_prod [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f g w : ℝ → X → ℝ} (h : Split T f g w) (h₁ : S ≤ T) (h₂ : T ≤ U)
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Icc S T)).prod μ))
    (hg : Integrable (Function.uncurry g) ((volume.restrict (Icc T U)).prod μ)) :
    Integrable (Function.uncurry w) ((volume.restrict (Icc S U)).prod μ) := by
  rw [pieces h₁ h₂, Measure.add_prod]
  refine (hf.congr ?_).add_measure (hg.congr ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.ae_left le_rfl S)] with p hp
    exact congrFun hp.symm p.2
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.ae_right le_rfl U)] with p hp
    exact congrFun hp.symm p.2

/-- Compute the integral of a glued quantity by the two given pieces. -/
theorem integral {f g w : ℝ → ℝ} (h : Split T f g w) (h₁ : S ≤ T) (h₂ : T ≤ U)
    (hf : IntegrableOn f (Icc S T)) (hg : IntegrableOn g (Icc T U)) :
    (∫ s in Icc S U, w s) = (∫ s in Icc S T, f s) + ∫ s in Icc T U, g s := by
  rw [adjacent h₁ h₂ (h.integrable h₁ h₂ hf hg),
    integral_congr_ae (h.ae_left le_rfl S), integral_congr_ae (h.ae_right le_rfl U)]

end Split

end BoltzmannBlowup.Fluid.Renormalized
