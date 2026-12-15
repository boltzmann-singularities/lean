module

public import BoltzmannBlowup.Fluid.Conclusion.Stage

/-!
# One sequence for both focusing behaviours and regular solutions

Theorem 1 (`th:main`) and Remark 2. The selection event at stage n
contains a regular family on the longer parabolic slab. At every
Knudsen number in this event the three choices are available. The
result with independent targets is specialised to one field only
after the compact-interval limits have been proved.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Parabolic

variable {ε : ℕ → ℝ} {T : ℝ} {u w : Field}

/-- The full diagonal, retaining the comparison data used in Remarks 3 and 4. -/
structure Diagonal (ε : ℕ → ℝ) (T : ℝ) (u w : Field) : Prop where
  /-- Positive Knudsen numbers. -/
  positive : ∀ n, 0 < ε n
  /-- Monotone choice. -/
  decreasing : StrictAnti ε
  /-- The incompressible limit. -/
  limit : Tendsto ε atTop (𝓝 0)
  /-- One initial temperature seed and a regular gas at each stage.
  The three solutions use the prescribed local Maxwellian at time zero. -/
  construction : ∃ ψ, Thermal.Seed ψ ∧ ∀ n, ∃ G, Stage (ε n) T u w ψ n G

/-- Both singular alternatives at the chosen scales. -/
theorem Diagonal.singular (hd : Diagonal ε T u w) (b : Bool) (n : ℕ) :
    ∃ F, Focused (ε n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b F := by
  obtain ⟨_,_,h⟩ := hd.construction
  obtain ⟨_,hs⟩ := h n
  obtain ⟨F,hf,_⟩ := hs.singular b
  exact ⟨F,hf⟩

/-- The same choice admits solutions smooth through the terminal time. -/
theorem Diagonal.regular (hd : Diagonal ε T u w) (n : ℕ) :
    ∃ F, Ready (ε n) T (S T n) (accuracy n) (rescaled u n) F ∧ SmoothThrough (ε n) T F := by
  obtain ⟨_,_,h⟩ := hd.construction
  obtain ⟨G,hs⟩ := h n
  exact ⟨G 0,hs.regular⟩

/-- The prescribed seed is independent of the parabolic scale. -/
theorem diagonal_with_seed {ψ : Vel → ℝ} (hT : 0 < T) (hu : NS T u) (hw : Profile T w)
    (hψ : Thermal.Seed ψ) :
    ∃ ε, Diagonal ε T u w ∧ ∀ n, ∃ G, Stage (ε n) T u w ψ n G := by
  obtain ⟨e,hp,hm,hl,h⟩ := decreasing_selection (eventual_stage hT hu hw hψ)
  exact ⟨e,⟨hp,hm,hl,ψ,hψ,h⟩,h⟩

/-- Existence of one strictly decreasing diagonal for all three families. -/
theorem exists_diagonal (hT : 0 < T) (hu : NS T u) (hw : Profile T w) : ∃ ε, Diagonal ε T u w := by
  obtain ⟨_,hψ⟩ := Thermal.seed_exists
  obtain ⟨e,hd,_⟩ := diagonal_with_seed hT hu hw hψ
  exact ⟨e,hd⟩

/-- Passage from the quantitative construction to all assertions of Theorem 1. -/
theorem Diagonal.conclusion (h : Diagonal ε T u w) (hT : 0 < T) (hu : NS T u) :
    FluidConclusion T u w := by
  refine ⟨ε,h.positive,h.decreasing,h.limit,fun b => ?_,?_⟩
  · choose F hf using h.singular b
    exact ⟨F,prepared hT hu h.limit (fun n => (hf n).toReady),
      fun n => ⟨(hf n).matching,(hf n).continued,(hf n).behaviour⟩⟩
  · choose G hg hu' using h.regular
    exact ⟨G,prepared hT hu h.limit hg,hu'⟩

end BoltzmannBlowup.Fluid
