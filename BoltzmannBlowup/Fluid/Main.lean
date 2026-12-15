module

public import BoltzmannBlowup.Fluid.Conclusion.Diagonal
public import BoltzmannBlowup.Fluid.Example.Main
public import BoltzmannBlowup.Fluid.External.Rate

/-!
# Prescription of a singular current in the fluid limit

Theorem 1 (`th:main`) of the fluid manuscript and its two applications
in §1. The diagonal construction first treats the fluid trajectory and
the prescribed current independently. Only the final application assumes
the whole-space trajectory and estimates of Alpöge and Buckmaster.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {T : ℝ} {u w : Field}

/-- Remark 2 for arbitrary smooth spatial representatives of the prescribed profile. -/
theorem independent (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    FluidConclusion T u w := by
  obtain ⟨_,h⟩ := exists_diagonal hT hu hw
  exact h.conclusion hT hu

/-- Theorem 1. The same solution appears in the hydrodynamic and focusing limits. -/
theorem fluid_theorem : FluidStatement :=
  fun _ hT _ hu hh => independent hT hu hh

/-- The unconditional example with zero fluid limit and a nonzero solenoidal swirl. -/
theorem unconditional (hT : 0 < T) :
    FluidConclusion T 0 (Example.selfSimilar T Example.swirl) :=
  independent hT (Example.ns_zero T) (Example.swirl_profile hT)

/-- Application of Theorem 1 conditional only on the whole-space input
of Alpöge and Buckmaster, Theorem 1.1 and (1.2)–(1.6). -/
theorem application (h : AlpogeBuckmaster u) : FluidConclusion (1/2) (twice u) (twice u) :=
  fluid_theorem (1/2) (by norm_num) (twice u) h.ns h.profile

end BoltzmannBlowup.Fluid
