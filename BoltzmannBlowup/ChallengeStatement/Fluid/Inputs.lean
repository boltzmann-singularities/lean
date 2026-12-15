module

public import BoltzmannBlowup.ChallengeStatement.Statement
public import BoltzmannBlowup.Fluid.Pressure.Main
public import BoltzmannBlowup.Fluid.External.Input
public import BoltzmannBlowup.Fluid.CompactProfile.Hypothesis

/-!
# The fluid hypotheses in the standalone statement

In Theorem 1 (`th:main`), the pressure is arbitrary. The canonical pressure
and all estimates on earlier slabs follow from the classical equations.
The same conversion applies to the viscosity-one solution in §1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Registry

open BoltzmannBlowupChallenge

variable {ν T : ℝ} {u w : Field} {dw : Rough.Gradient}

/-- The two lists of directional derivatives agree for every function. -/
theorem coordinate_eq : Incompressible.xDeriv = Regular.xDeriv := by
  funext l f
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Incompressible.xDeriv, Regular.xDeriv, ih]
    rfl

/-- Recover the strong solution and pressure estimates from the given velocity. -/
theorem flow (hT : 0 < T) (h : Incompressible.ClassicalFlow ν T u) : StrongFlow ν T u := by
  apply (classicalFlow_iff_strongFlow hT).mp
  refine ⟨fun S hS i => ?_, h.compact, h.div, h.time, h.time_cont, h.equation⟩
  have hs := h.velocity S hS i
  refine ⟨hs.smooth, ?_, ?_⟩
  · rw [← coordinate_eq]
    exact hs.mem
  · rw [← coordinate_eq]
    exact hs.limit

open CompactProfile

/-- The standalone derivative constraint is the closed matrix graph. -/
theorem in_graph (z : Incompressible.X) : z.val ∈ matrixGraph := by
  let A : Rough.Data := (z.val.fst,fun i => z.val.snd i)
  have ha : Rough.FiniteX A := ⟨Lp.memLp _,fun _ => Lp.memLp _⟩
  have he : pair A ha = matrixEquiv z.val := by
    apply WithLp.ofLp_injective 1
    refine Prod.ext ?_ (PiLp.ext fun i => ?_)
    · exact Lp.toLp_coeFn z.val.fst (Lp.memLp _)
    · exact Lp.toLp_coeFn (z.val.snd i) (Lp.memLp _)
  change matrixEquiv z.val ∈ graph
  rw [← he]
  exact (mem_graph A ha).mpr z.property

/-- The two clauses of (H) transfer without a change of norm. -/
theorem compact (h : Incompressible.Hypothesis T w dw) : CompactProfile.H T w dw := by
  obtain ⟨⟨f,hf,hk⟩,hl⟩ := h
  let e : C(Incompressible.X,MatrixX) := ⟨fun z => ⟨z.val,in_graph z⟩,
    continuous_subtype_val.subtype_mk in_graph⟩
  exact ⟨⟨fun r => e.comp (f r),hf,post_compact hk e⟩,hl⟩

/-- Pass the smooth target to the profile theorem. -/
theorem profile (hT : 0 < T) (h : Incompressible.Profile T w) : Profile T w :=
  (Profile.iff_compact hT).mpr ⟨h.1,h.2.1,compact h.2.2⟩

/-- For a weak target keep the prescribed representatives of the columns. -/
theorem rough (hT : 0 < T) (h : Incompressible.RoughProfile T w dw) : RoughProfile T w dw :=
  (RoughProfile.iff_compact hT).mpr
    ⟨fun t ht => ⟨(h.1 t ht).value, (h.1 t ht).column⟩,
      h.2.1,h.2.2.1,compact h.2.2.2⟩

/-- The external premise supplies precisely the velocity, similarity profile
and estimates used to deduce compactness. -/
theorem input (h : Incompressible.AlpogeBuckmaster u) : AlpogeBuckmaster u := by
  obtain ⟨W,hW,he⟩ := h.asymptotics
  exact ⟨flow zero_lt_one h.flow, W,
    ⟨hW.smooth, hW.continuous, hW.gradient, hW.decay, hW.period⟩, he⟩

end BoltzmannBlowup.Fluid.Registry
