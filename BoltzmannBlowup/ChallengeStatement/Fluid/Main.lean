module

public import BoltzmannBlowup.ChallengeStatement.Statement
public import BoltzmannBlowup.ChallengeStatement.Fluid.Inputs
public import BoltzmannBlowup.ChallengeStatement.Fluid.Global
public import BoltzmannBlowup.Fluid.LerayEntropy.Applications
public import BoltzmannBlowup.Fluid.FocusTrace.Endpoint
public import BoltzmannBlowup.Fluid.GaussianPulse.Main

/-!
# The fluid theorem and applications in the standalone statement

Theorem 1 (`th:main`), independent prescription of the target in Remark 2,
the second derivative bound in Remark 3 and the global limit of Remark 4.
The application at time one half uses only the conditional fluid input of §1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Registry

open BoltzmannBlowupChallenge

variable {T : ℝ} {u w : Field} {dw : Rough.Gradient} {e : ℕ → ℝ} {σ : ℕ → ℕ}

/-- The strong phase trace and the divergent velocity integrals hold for
the very same representatives. Initial entropy is strictly positive. -/
theorem singularTrace {b : Bool} {ε U S d : ℝ} {F : Gas} (hT : 0 < T)
    (hf : Focused ε T U S d u w b F) : Incompressible.SingularTrace T b F := by
  refine ⟨hf.heavy,hf.heavy.entropy_pos hf.initial (hf.trace.entropy_integrable _ ⟨le_rfl,hT.le⟩),
    hf.origin.first_top,?_,fun _ ht _ => ⟨hf.origin.density_integrable_iff ht,
      hf.origin.current_integrable_iff ht⟩⟩
  rintro rfl
  exact hf.origin.mass_top

/-- Keep the Knudsen sequence, the common subsequence and the smooth family. -/
theorem prescribed (hT : 0 < T) (hd : GlobalDiagonal e T u w σ)
    {alt : ℝ → Bool → Gas → Prop}
    (hs : ∀ b : Bool, ∃ F, Incompressible.Family e T u σ F ∧
      ∀ n, Incompressible.SingularTrace T b (F n) ∧ Incompressible.Continued (e n) T (F n) ∧
        alt (e n) b (F n)) :
    Incompressible.Prescribed T u alt := by
  obtain ⟨F,G,h,q,v,A,ha,hl,hf⟩ := hd.regular
  exact ⟨e, hd.diagonal.positive, hd.diagonal.decreasing, hd.diagonal.limit,
    σ, hd.increasing, hs, F, family hT ha hl, fun n => regular (hf n)⟩

/-- Both singular alternatives for a smooth target. -/
theorem conclusion (hT : 0 < T) (hc : GlobalConclusion T u w) :
    Incompressible.Prescription T u w := by
  obtain ⟨e,σ,hd⟩ := hc
  refine prescribed hT hd fun b => ?_
  obtain ⟨F,G,h,q,v,A,ha,hl,hf⟩ := hd.singular b
  refine ⟨F, family hT ha hl, fun n => ?_⟩
  have hm := (hf n).matching
  refine ⟨singularTrace hT (hf n), extension (hf n).continued, ⟨hm.mem, hm.limit, hm.rate⟩, ?_⟩
  cases b
  · exact (hf n).behaviour
  · have hb : BoundedDensity (e n) T w (F n) := (hf n).behaviour
    exact ⟨hb.bound, hb.limit, hb.quotient, hb.third, hb.second, hb.focus⟩

/-- The exceptional slices of the gas built from the Gaussian series.
Its rates can differ from those for the compact construction. -/
theorem gaussian_trace {b : Bool} {ε U S d : ℝ} {F : Gas} (hT : 0 < T)
    (hf : GaussianPulse.Realization ε T U S d u w b F) : Incompressible.SingularTrace T b F := by
  have hn : b = true → Integrable (F T 0) := by
    rintro rfl
    have hb : BoundedDensity ε T w F := hf.behaviour
    exact hb.focus.1 _ ⟨hT.le,le_rfl⟩ 0
  refine ⟨hf.heavy,hf.heavy.entropy_pos hf.initial (hf.trace.entropy_integrable _ ⟨le_rfl,hT.le⟩),
    hf.origin.first_top,?_,fun _ ht _ => ⟨hf.origin.density_integrable_iff hn ht,
      hf.origin.current_integrable_iff ht⟩⟩
  rintro rfl
  exact hf.origin.mass_top

/-- Use the actual families with the data of (3.4) and (5.1). Their
three global extensions have a common subsequence of indices. -/
theorem gaussian_prescribed (hT : 0 < T) (hd : GaussianPulse.GlobalSelection e T u w σ)
    {alt : ℝ → Bool → Gas → Prop}
    (hs : ∀ {ε U S d : ℝ} {z : Field} {b : Bool} {F : Gas},
      GaussianPulse.Realization ε T U S d z w b F → alt ε b F) :
    Incompressible.Prescribed T u alt := by
  obtain ⟨ψ,P,R,F,G,L,h⟩ := hd.witnesses
  obtain ⟨k,q,v,A,hl⟩ := h.regular_limit
  refine ⟨e,hd.diagonal.positive,hd.diagonal.decreasing,hd.diagonal.limit,σ,h.increasing,
    fun b => ?_,fun n => R n 0,family hT h.regular hl,fun n => regular (h.scale n).regular.2⟩
  obtain ⟨k',q',v',A',hl'⟩ := h.singular_limit b
  exact ⟨F b,family hT (h.singular b) hl',fun n => ⟨gaussian_trace hT (h.realized b n),
    extension (h.realized b n).continued,hs (h.realized b n)⟩⟩

/-- The Gaussian realisations give both singular alternatives for a smooth target. -/
theorem gaussian_conclusion (hT : 0 < T) (hc : GaussianPulse.GlobalConclusion T u w) :
    Incompressible.Prescription T u w := by
  obtain ⟨e,σ,hd⟩ := hc
  refine gaussian_prescribed hT hd ?_
  intro ε U S d z b F hf
  have hm := hf.matching
  refine ⟨⟨hm.mem,hm.limit,hm.rate⟩,?_⟩
  cases b
  · exact hf.behaviour
  · have hb : BoundedDensity ε T w F := hf.behaviour
    exact ⟨hb.bound,hb.limit,hb.quotient,hb.third,hb.second,hb.focus⟩

/-- Theorem 1 using precisely the two profile conditions for the same fluid field. -/
theorem same_field (hT : 0 < T) (hu : Incompressible.ClassicalFlow 2 T u)
    (hw : Incompressible.Hypothesis T u (Incompressible.derivative u)) :
    Incompressible.Prescription T u u := by
  have hn := flow hT hu
  exact gaussian_conclusion hT (GaussianPulse.global_independent hT hn ((hn.profile_iff_compact hT).mpr (compact hw)))

/-- Independent prescription, including the diagonal case w = u of Theorem 1. -/
theorem independent (hT : 0 < T) (hu : Incompressible.ClassicalFlow 2 T u)
    (hw : Incompressible.Profile T w) : Incompressible.Prescription T u w :=
  gaussian_conclusion hT (GaussianPulse.global_independent hT (flow hT hu) (profile hT hw))

/-- The version for prescribed weak gradients, with no smoothness of the target. -/
theorem weak (hT : 0 < T) (hu : Incompressible.ClassicalFlow 2 T u)
    (hw : Incompressible.RoughProfile T w dw) : Incompressible.WeakPrescription T u w dw := by
  have hw' := rough hT hw
  obtain ⟨e,σ,hd⟩ := GaussianPulse.global_independent hT (flow hT hu) (Rough.regular_profile hT hw')
  refine gaussian_prescribed hT hd ?_
  intro ε U S d z b F hf
  have hm := Rough.transfer_matches hT hw' hf.matching
  refine ⟨⟨hm.mem, ?_, hm.limit, hm.rate⟩, ?_⟩
  · intro t htime
    obtain ⟨hs,hdiff⟩ := hm.regular t htime
    exact ⟨⟨hs.value, hs.column⟩, hdiff⟩
  · cases b
    · exact hf.behaviour
    · have hy := Rough.transfer_bounded hT hw' hf.behaviour
      exact ⟨hy.bound, hy.limit, hy.quotient, hy.third, hy.second, hy.focus⟩

/-- A nonzero self-similar target with zero background velocity. -/
theorem example_zero (hT : 0 < T) :
    ∃ Φ : Vel → Vel, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Incompressible.solenoidal Φ ∧
      Φ ≠ 0 ∧ Incompressible.Prescription T 0 (fun t => Incompressible.rescale
        (Incompressible.ell T t)⁻¹ Φ) :=
  ⟨Example.swirl, Example.swirl_smooth, Example.swirl_compact, Example.swirl_div,
    Example.swirl_ne, gaussian_conclusion hT (GaussianPulse.global_unconditional hT)⟩

/-- Conditional application to the viscosity-one trajectory, rescaled to viscosity two. -/
theorem application (h : Incompressible.AlpogeBuckmaster u) :
    Incompressible.Prescription (1/2) (Incompressible.twice u) (Incompressible.twice u) :=
  gaussian_conclusion (by norm_num) (GaussianPulse.global_application (input h))

end BoltzmannBlowup.Fluid.Registry
