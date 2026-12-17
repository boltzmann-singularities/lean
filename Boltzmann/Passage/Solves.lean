module

public import Boltzmann.Passage.Sequence

/-!
# Passing to the nonlinear equation

This is the first part of §5. The regularised solutions inherit a
common majorant from the transport bound, so that the characteristic
identities pass through time one without assigning a pointwise value
to the right-hand side there. We recover every clause of `Solves`,
including distributional evolution and the scattering limit.

Section 5 (`sec:limit`). See `PhaseConverges.solves` and `UniformPhaseLimit.solves`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Topology Set Passage

variable {p γ s η : ℝ} {N : Bool} {D : Gas}

/-- A single converging sequence of regularised solutions, with the
estimates of §4, produces a solution on the entire slab. -/
theorem PhaseConverges.solves {F : ℕ → Gas} {f : Gas} {g : Vel → Vel → ℝ}
    {n : ℕ → ℕ} {ε : ℝ} (hc : PhaseConverges F f) (hp : Parameters p γ s N)
    (L : AngularLaw s N) (hε : 0 ≤ ε) (hn : Tendsto n atTop atTop) (hn' : ∀ i, 0 < n i)
    (hD : TransportWeight D) (hu : UniformWords p η (fun _ => ε) F D)
    (hr : ∀ i, Regularized p (radialApprox γ (n i)) (L.μn (n i)) g 2 (F i))
    (hf : PhaseRegular 0 f) :
    Solves γ L.μ g f ∧ CharacteristicIdentity f (source γ L.μ f) := by
  obtain ⟨A,M,hA,hF,hf'⟩ := common_slices (by linarith [hp.p_gt]) hε hu hc hf
  obtain ⟨B,hB⟩ := line_majorant hp L hn' hD hr hu
  have hs := regular_source hp L hn' hr
  have hq : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v,
      Tendsto (fun i => sources γ L n F i t x v) atTop (𝓝 (source γ L.μ f t x v)) := by
    intro t ht ht'
    have ht₁ := Ioo_subset_Icc_self ht
    exact source_convergence hp L hA hn (fun i => hF i t ht₁) (hf' t ht₁)
      (hc.pointwise t ht₁) ht'
  have hid := characteristicIdentity_of_tendsto (fun i => (hs i).2) hc.pointwise hB hq
  have hcont : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) :=
    hc.locallyUniformly.continuousOn (Eventually.of_forall fun i => (hr i).continuous).frequently
  refine ⟨⟨hc.initial (fun i => (hr i).initial), hc.nonneg (fun i => (hr i).nonneg), hcont,
    ?_, fun _ ht ht' => classical_of_identity hp L hA hf' hcont hid
      (fun y v => (hB.limit hq y v).1) ht ht'⟩, hid⟩
  exact distributional_of_tendsto (by linarith [hp.p_gt] : 3 < p)
    (fun i => (hs i).2)
    (fun i => (hr i).continuous.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun i => (hs i).1) (fun i t ht => (hF i t (Ioo_subset_Icc_self ht)).weight)
    hc.pointwise hB hq

/-- Apply the limit theorem to every member of the family, using its
own subsequence and the order-independent smallness range. -/
theorem UniformPhaseLimit.solves {α : Type*} {ε : α → ℝ} {F : α → ℕ → Gas}
    {G f : α → Gas} {φ : α → ℕ → ℕ} {J : ℕ → ℕ}
    (h : UniformPhaseLimit p ε F G φ f)
    (hp : Parameters p γ s N) (L : AngularLaw s N) (hε : ∀ a, 0 ≤ ε a)
    (hn : Tendsto J atTop atTop) (hn' : ∀ i, 0 < J i) (hD : TransportWeight D)
    (hu : UniformWords p η (fun a : α × ℕ => ε a.1) (fun a => F a.1 a.2) D)
    (hr : ∀ a i, Regularized p (radialApprox γ (J i)) (L.μn (J i)) (G a 0) 2 (F a i)) (a : α) :
    Solves γ L.μ (G a 0) (f a) ∧ CharacteristicIdentity (f a) (source γ L.μ (f a)) := by
  have hw : UniformWords p η (fun _ => ε a) (F a ∘ φ a) D :=
    hu.reindex (fun i => (a,φ a i))
  exact (h.converges a).solves hp L (hε a) (hn.comp (h.strict a).tendsto_atTop)
    (fun _ => hn' _) hD hw (fun _ => hr a _) (h.regular a)

end Boltzmann
