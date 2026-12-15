module

public import BoltzmannBlowup.Fluid.CompactProfile.Liminf
public import BoltzmannBlowup.Fluid.CompactProfile.Literal
public import BoltzmannBlowup.Fluid.Hydro.Space

/-!
# Hypothesis (H) in the path Banach space

The smooth and weak versions of `eq:profile` are exactly relative
compactness in C([1/4,4],X) and positivity of the rescaled real liminf.
For a known Navier–Stokes trajectory all slice, gradient and divergence
requirements are automatic.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- Hypothesis (H) with compact closure in the continuous path space
and the Euclidean tensor gradient norm in the liminf. -/
def H (T : ℝ) (w : Field) (dw : Gradient) : Prop :=
  MatrixCompact T w ∧
    0 < liminf (fun t => Real.sqrt (ell T t) * homogeneous (dw t)) (𝓝[<] T)

end BoltzmannBlowup.Fluid.CompactProfile

namespace BoltzmannBlowup.Fluid

open CompactProfile Rough

variable {ν T : ℝ} {w : Field} {dw : Gradient}

/-- The profile hypothesis for solenoidal fields with specified weak
gradient columns, including Remark 2 of the manuscript. -/
theorem RoughProfile.iff_compact (hT : 0 < T) :
    RoughProfile T w dw ↔
      (∀ t ∈ Ico 0 T, FiniteX (atTime w dw t)) ∧
      (∀ t ∈ Ico 0 T, Weak (atTime w dw t)) ∧
      (∀ t ∈ Ico 0 T, DivFree (atTime w dw t)) ∧
      CompactProfile.H T w dw := by
  constructor
  · intro h
    have hc := (weak_iff h.mem h.weak).mpr ⟨h.continuous,h.net⟩
    exact ⟨h.mem,h.weak,h.div,matrix_compact_iff.mpr hc,(hc.liminf_iff hT h.mem h.weak).mpr h.lower⟩
  · rintro ⟨hm,hw,hd,hk,hl⟩
    have hc := matrix_compact_iff.mp hk
    obtain ⟨ht,hn⟩ := (weak_iff hm hw).mp hc
    exact ⟨hm,hw,hd,ht,hn,(hc.liminf_iff hT hm hw).mp hl⟩

/-- Exact equivalence for prescribed smooth solenoidal profiles. -/
theorem Profile.iff_compact (hT : 0 < T) :
    Profile T w ↔
      (∀ t ∈ Ico 0 T, MemX (w t)) ∧ (∀ t ∈ Ico 0 T, solenoidal (w t)) ∧
      CompactProfile.H T w (derivative w) := by
  constructor
  · intro h
    exact ⟨h.mem,h.div,((RoughProfile.iff_compact hT).mp (of_smooth h)).2.2.2⟩
  · rintro ⟨hm,hd,hk,hl⟩
    have hc := matrix_compact_iff.mp hk
    obtain ⟨ht,hn⟩ := (smooth_iff hm).mp hc
    have hm' : ∀ t ∈ Ico 0 T, FiniteX (atTime w (derivative w) t) :=
      fun t hy => finite_classical (hm t hy)
    have hw' : ∀ t ∈ Ico 0 T, Weak (atTime w (derivative w) t) :=
      fun t hy => weak_classical ((hm t hy).1.of_le (by simp))
    exact ⟨hm,hd,ht,hn,(hc.liminf_iff hT hm' hw').mp hl⟩

/-- For a Navier–Stokes velocity the two clauses in (H) alone are
equivalent to the full profile hypothesis of Theorem 1. -/
theorem StrongFlow.profile_iff_compact (h : StrongFlow ν T w) (hT : 0 < T) :
    Profile T w ↔ CompactProfile.H T w (derivative w) := by
  rw [Profile.iff_compact hT]
  exact ⟨fun he => he.2.2,
    fun he => ⟨fun _ ht => h.memX ht,fun _ ht => h.solenoidal ht,he⟩⟩

end BoltzmannBlowup.Fluid
