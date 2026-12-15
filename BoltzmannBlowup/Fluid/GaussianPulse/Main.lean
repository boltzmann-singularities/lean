module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Plane
public import BoltzmannBlowup.Fluid.GaussianPulse.Formula
public import BoltzmannBlowup.Fluid.PlaneApprox.Main
public import BoltzmannBlowup.Fluid.CompactProfile.Hypothesis
public import BoltzmannBlowup.Fluid.Example.Main
public import BoltzmannBlowup.Fluid.External.Rate
public import BoltzmannBlowup.Fluid.Pressure.Main

/-!
# Prescribing the fluid profile with the Gaussian pulse

Theorem 1 (`th:main`) and Remarks 2–4. The global result includes the
exact data (5.1), with the Gaussian in (3.4), for the solutions giving
the Leray limits. The only conditional application concerns a particular
singular viscosity-one trajectory.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open CompactProfile Rough

variable {T : ℝ} {u w : Field}

/-- The plane packets (3.1), Gaussian superposition (3.4), thermal
preparation (5.1), upper truncations, and global limits of Remark 4
all concern a single set of witnesses. -/
theorem exact_construction (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    ∃ e σ ψ P R F G L, ExactConstruction e T u w σ ψ P R F G L :=
  construction_of_approximation PlaneApprox.approximation hT hu hw

/-- A smooth fluid trajectory and an independently prescribed profile.
The global extensions have a common subsequence in Remark 4. -/
theorem global_independent (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    GlobalConclusion T u w := by
  obtain ⟨e,σ,_,_,_,_,_,_,h⟩ := exact_construction hT hu hw
  exact ⟨e,σ,h.global⟩

/-- The assertion of Theorem 1 for the original Gaussian superposition. -/
theorem fluid_statement : FluidStatement :=
  fun _ hT _ hu hw => (global_independent hT hu hw).fluid

/-- Theorem 1 with classical pressure and the two clauses of (H).
The same field occurs in both limits. -/
theorem global_classical_compact (hT : 0 < T) (hu : ClassicalFlow 2 T u)
    (hc : MatrixCompact T u)
    (hl : 0 < liminf (fun t => Real.sqrt (ell T t) * homogeneous (derivative u t)) (𝓝[<] T)) :
    GlobalConclusion T u u := by
  have hn := (classicalFlow_iff_NS hT).mp hu
  exact global_independent hT hn ((hn.profile_iff_compact hT).mpr ⟨hc,hl⟩)

/-- The explicit nonzero self-similar profile for a zero fluid trajectory
does not require an external singular solution. -/
theorem global_unconditional (hT : 0 < T) :
    GlobalConclusion T 0 (Example.selfSimilar T Example.swirl) :=
  global_independent hT (Example.ns_zero T) (Example.swirl_profile hT)

/-- Application with the same singular field in the hydrodynamic and
focusing limits. Only the cited whole-space input is assumed. -/
theorem global_application (h : AlpogeBuckmaster u) :
    GlobalConclusion (1/2) (twice u) (twice u) :=
  global_independent (by norm_num) h.ns h.profile

end BoltzmannBlowup.Fluid.GaussianPulse
