module

public import BoltzmannBlowup.Torus.Construction.SlabFacts
public import BoltzmannBlowup.Torus.Conservation.Entropy
public import BoltzmannBlowup.Torus.Conservation.Laws

/-!
# The input of the global continuation

Section 5 (`sec:global`) continues the solution from time two. Its input is
collected in `SlabFacts`. `slabFacts_of_fourier` proves every field from the
results of §2.5 (conservation, entropy), §2.4 (continuity) and the counting
estimates `eq:plane` (2.4), given the uniform Fourier bound `eq:four` (4.3)
at time two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- The amplitude threshold below which all results on `[0,2]` hold. -/
def ε₂ : ℝ := min (Classical.choose slab_conservation) (Classical.choose slab_continuity)

/-- The threshold `ε₂` is positive. -/
theorem ε₂_pos : 0 < ε₂ :=
  lt_min (Classical.choose_spec slab_conservation).1 (Classical.choose_spec slab_continuity).1

/-- The threshold `ε₂` is below `ε₁`. -/
theorem ε₂_le : ε₂ ≤ ε₁ :=
  (min_le_left _ _).trans (Classical.choose_spec slab_conservation).2.1

/-- Every field of `SlabFacts` from §2–§4, given the Fourier bound (4.3) at time two. -/
theorem slabFacts_of_fourier (hF : FourierUniform) {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₂) :
    SlabFacts d := by
  have hd1 := hds.trans ε₂_le
  obtain ⟨hcons, hE, hV, hw⟩ :=
    (Classical.choose_spec slab_conservation).2.2 d hd (hds.trans (min_le_left _ _))
  obtain ⟨hc, -⟩ :=
    (Classical.choose_spec slab_continuity).2.2 d hd (hds.trans (min_le_right _ _))
  have hent := slab_entropy hd hd1 hE hV
  obtain ⟨C, -, hlog⟩ := slab_log_bound hd hd1
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_two, le_rfl⟩
  refine ⟨hcons, hc, fun t ht => (hent t ht).1, ?_, ⟨C, fun x v => (hlog 2 h2 x v).2⟩, hw,
    ⟨_, (Classical.choose_spec slab_profile) d hd hd1⟩, slab_density hd hd1, hF⟩
  exact (hent 2 h2).2

end BoltzmannBlowup.Torus
