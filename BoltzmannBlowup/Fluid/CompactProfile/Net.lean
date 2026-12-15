module

public import BoltzmannBlowup.Fluid.CompactProfile.Value
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Finite nets in the continuous path space

The rescaled paths in hypothesis (H), `eq:profile`, take values in a
complete metric space. Compactness of the closure thus agrees with
uniform approximation by finitely many paths from the family itself.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- Relative compactness in a complete metric space is equivalent to
finite nets with centers indexed by members of the original family. -/
theorem compact_range_iff {E I : Type*} [MetricSpace E] [CompleteSpace E] (f : I → E) :
    IsCompact (closure (range f)) ↔
      ∀ δ > (0 : ℝ), ∃ F : Finset I, ∀ i, ∃ j ∈ F, dist (f i) (f j) ≤ δ := by
  classical
  constructor
  · intro hc δ hδ
    obtain ⟨s,hs,hf,he⟩ := exists_finite_cover_balls_of_isCompact_closure hc hδ
    let := hf.fintype
    choose pick hp using fun y : s => (show ∃ i, f i = y.val from hs y.property)
    refine ⟨Finset.univ.image pick,?_⟩
    intro i
    have hi := he (mem_range_self i)
    obtain ⟨y,hy,hi'⟩ := mem_iUnion₂.mp hi
    refine ⟨pick ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    rw [hp]
    exact (Metric.mem_ball.mp hi').le
  · intro hn
    suffices ht : TotallyBounded (range f) from isCompact_iff_totallyBounded_isComplete.mpr
      ⟨ht.closure,isClosed_closure.isComplete⟩
    refine Metric.totallyBounded_iff.mpr fun δ hδ => ?_
    obtain ⟨F,hF⟩ := hn (δ / 2) (half_pos hδ)
    refine ⟨f '' (F : Set I),F.finite_toSet.image f,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,he⟩ := hF i
    exact mem_iUnion₂.mpr ⟨f j,⟨j,hj,rfl⟩,he.trans_lt (half_lt_self hδ)⟩

/-- The observation interval [1/4,4] is compact. -/
scoped instance window_compact : CompactSpace (↥profileWindow) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The complete uniform path space C([1/4,4],X). -/
abbrev Curve := C(↥profileWindow,X)

/-- Relative compactness of the rescaled paths in C([1/4,4],X). The
velocity alone determines each point of X. -/
def RelativeCompact (T : ℝ) (w : Field) : Prop :=
  ∃ f : ↥(scaleRange T) → Curve,
    (∀ r s, value (f r s) =ᵐ[volume] profilePath T w r.val s.val) ∧
    IsCompact (closure (range f))

/-- The finite-net formulation at the original real scales, with
uniform distance expressed by a prescribed formula on representatives. -/
theorem uniform_net_iff {T : ℝ} {d : ℝ → ℝ → ℝ → ℝ}
    (f : ↥(scaleRange T) → Curve)
    (hd : ∀ r b s, dist (f r s) (f b s) = d r.val b.val s.val) :
    IsCompact (closure (range f)) ↔
      ∀ δ > (0 : ℝ), ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
        ∀ r ∈ scaleRange T, ∃ b ∈ R, ∀ s ∈ profileWindow, d r b s ≤ δ := by
  classical
  rw [compact_range_iff]
  constructor
  · intro hc δ hδ
    obtain ⟨F,hF⟩ := hc δ hδ
    refine ⟨F.image Subtype.val,?_,?_⟩
    · intro r hr
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      exact a.property
    · intro r hr
      obtain ⟨b,hb,he⟩ := hF ⟨r,hr⟩
      refine ⟨b.val,Finset.mem_image_of_mem _ hb,?_⟩
      intro s hs
      exact (hd ⟨r,hr⟩ b ⟨s,hs⟩).symm.trans_le ((ContinuousMap.dist_le hδ.le).mp he _)
  · intro hn δ hδ
    obtain ⟨R,hR,he⟩ := hn δ hδ
    let pick : ↥R → ↥(scaleRange T) := fun b => ⟨b.val,hR b.val b.property⟩
    refine ⟨R.attach.image pick,?_⟩
    intro r
    obtain ⟨b,hb,hq⟩ := he r.val r.property
    refine ⟨pick ⟨b,hb⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),?_⟩
    refine (ContinuousMap.dist_le hδ.le).mpr fun s => ?_
    rw [hd]
    exact hq s.val s.property

end BoltzmannBlowup.Fluid.CompactProfile
