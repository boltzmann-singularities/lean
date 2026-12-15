module

public import BoltzmannBlowup.Fluid.CompactProfile.Hypothesis
public import BoltzmannBlowup.Fluid.LerayEntropy.Applications
public import BoltzmannBlowup.Fluid.Pressure.Main

/-!
# The fluid conclusion from the literal compactness hypothesis

In Theorem 1 (`th:main`), use `eq:NS` with unrestricted pressure and
`eq:profile` with compact closure in C([1/4,4],X) and an actual liminf.
We also record the independent smooth and weak targets of Remark 2
and verify both clauses for the cited whole-space input.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open CompactProfile Rough LerayEntropy

variable {T : ℝ} {u w : Field} {dw : Gradient}

/-- Theorem 1 with the classical flow, the two clauses of (H), and
the global continuations and limits of Remark 4. -/
theorem global_classical_compact (hT : 0 < T) (hu : ClassicalFlow 2 T u)
    (hc : MatrixCompact T u)
    (hl : 0 < liminf (fun t => Real.sqrt (ell T t) * homogeneous (derivative u t)) (𝓝[<] T)) :
    GlobalConclusion T u u := by
  have hn := (classicalFlow_iff_NS hT).mp hu
  exact global_theorem hT hn ((hn.profile_iff_compact hT).mpr ⟨hc,hl⟩)

/-- Remark 2 for smooth targets with compact closure in path space. -/
theorem global_independent_compact (hT : 0 < T) (hu : ClassicalFlow 2 T u)
    (hm : ∀ t ∈ Ico 0 T, MemX (w t)) (hd : ∀ t ∈ Ico 0 T, solenoidal (w t))
    (hh : CompactProfile.H T w (derivative w)) : GlobalConclusion T u w :=
  global_independent hT ((classicalFlow_iff_NS hT).mp hu)
    ((Profile.iff_compact hT).mpr ⟨hm,hd,hh⟩)

/-- Remark 2 for target fields specified by weak gradients. The same
subsequence works for the three families of Remark 4. -/
theorem global_rough_compact (hT : 0 < T) (hu : ClassicalFlow 2 T u)
    (hm : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t))
    (hw : ∀ t ∈ Ico 0 T, Weak (atTime w dw t))
    (hd : ∀ t ∈ Ico 0 T, DivFree (atTime w dw t))
    (hh : CompactProfile.H T w dw) :
    ∃ e σ, GlobalDiagonal e T u (Rough.regularise T w) σ ∧
      ∀ b : Bool, ∃ F G h q v A, GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
        ∀ n, RoughMatches (e n) T w dw (F n) ∧ Continued (e n) T (F n) ∧
          if b then RoughBoundedDensity (e n) T w dw (F n) else Concentrates T (F n) :=
  global_rough hT ((classicalFlow_iff_NS hT).mp hu)
    ((RoughProfile.iff_compact hT).mpr ⟨hm,hw,hd,hh⟩)

/-- Verification of the path-space version of (H) from the same
conditional whole-space input as in the manuscript. -/
theorem AlpogeBuckmaster.compact_hypothesis (h : AlpogeBuckmaster u) :
    CompactProfile.H (1/2) (twice u) (derivative (twice u)) :=
  (h.ns.profile_iff_compact (by norm_num)).mp h.profile

end BoltzmannBlowup.Fluid
