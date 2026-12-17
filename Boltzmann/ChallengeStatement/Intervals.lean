module

public import Boltzmann.ChallengeStatement.Competitors

/-!
# Uniqueness on any initial subinterval

Proposition 4 in §6 (`sec:consequences`) permits a competitor on an
arbitrary initial subinterval of [0,2]. For each time T in that set,
restrict the same competitor to [0,T]. All times strictly between zero
and T belong to the interior of the original interval. This reduction
requires no equation at the right endpoint or at time one.

See `InitialInterval` and `eq_on_initial_interval`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology
open scoped Real

/-- A subset of the slab containing zero and closed downwards within
the slab. No assumption is made on inclusion of the supremum. -/
def InitialInterval (I : Set ℝ) : Prop :=
  I ⊆ Icc (0 : ℝ) 2 ∧ 0 ∈ I ∧
    ∀ t ∈ I, ∀ u ∈ Icc (0 : ℝ) 2, u ≤ t → u ∈ I

/-- The closed initial intervals, including the singleton at zero. -/
theorem initialInterval_Icc {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 2) :
    InitialInterval (Icc 0 T) :=
  ⟨Icc_subset_Icc le_rfl hT.2, ⟨le_rfl, hT.1⟩,
    fun _ ht _ hu hut => ⟨hu.1, hut.trans ht.2⟩⟩

/-- An open right endpoint is allowed even when the interval ends at
the focus or extends to the end of the slab. -/
theorem initialInterval_Ico {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 2) :
    InitialInterval (Ico 0 T) :=
  ⟨fun _ ht => ⟨ht.1, ht.2.le.trans hT.2⟩, ⟨le_rfl, hT.1⟩,
    fun _ ht _ hu hut => ⟨hu.1, hut.trans_lt ht.2⟩⟩

/-- Uniqueness on the whole interval of a competitor in Proposition 4.
Only the characteristic equation at ordinary interior times is required.
The amplitude threshold and the distinguished solution are unchanged. -/
theorem eq_on_initial_interval {p γ s : ℝ} {N : Bool} {β : ℝ → ℝ}
    (hp : Parameters p γ s N) (hm : AEMeasurable β angleVolume)
    (hβ : ∀ᵐ θ ∂angleVolume, 0 ≤ β θ)
    (hn : N = true → BoltzmannChallenge.AngularNoncutoff β s)
    (hc : N = false → BoltzmannChallenge.AngularCutoff β)
    {d : Vel → Vel → ℝ} {f g : Gas} {I : Set ℝ}
    (hu : BoltzmannChallenge.UniqueSolution p γ N β d f)
    (hI : InitialInterval I) (hi : ∀ x v, g 0 x v = d x v)
    (h₀ : ∀ t ∈ I, ∀ x v, 0 ≤ g t x v)
    (hg : ContinuousOn (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) (I ×ˢ univ))
    (he : ∀ t ∈ interior I, t ≠ 1 → ∀ x v, ∃ q : ℝ,
      HasDerivAt (fun u => g u (x + (u - t) • v) v) q t ∧
      if N then Tendsto (fun b => BoltzmannChallenge.Q γ
        ((BoltzmannChallenge.angular β).restrict (Ici b)) (g t x) v) (𝓝[>] 0) (𝓝 q)
      else BoltzmannChallenge.Q γ (BoltzmannChallenge.angular β) (g t x) v = q)
    (hv : N = true → ∀ t ∈ interior I, t ≠ 1 → ∀ x, ContDiff ℝ 2 (g t x))
    (hb : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ I, ∀ x v, g t x v ≤ A * BoltzmannChallenge.W p t x v) :
    ∀ t ∈ I, ∀ x v, g t x v = f t x v := by
  intro T hT
  have hs := hI.1 hT
  have hsub : Icc 0 T ⊆ I := fun _ ht =>
    hI.2.2 T hT _ ⟨ht.1, ht.2.trans hs.2⟩ ht.2
  have hopen : Ioo 0 T ⊆ interior I :=
    interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
  obtain ⟨A, hA, hW⟩ := hb
  exact eq_of_physical_characteristics hp hm hβ hn hc hu hs hi
    (fun t ht => h₀ t (hsub ht)) (hg.mono (prod_mono hsub (Subset.refl _)))
    (fun t ht => he t (hopen ht)) (fun hN t ht => hv hN t (hopen ht))
    ⟨A, hA, fun t ht => hW t (hsub ht)⟩ T ⟨hs.1, le_rfl⟩

end Boltzmann
