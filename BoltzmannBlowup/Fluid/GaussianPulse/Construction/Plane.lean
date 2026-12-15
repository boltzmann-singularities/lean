module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Main
public import BoltzmannBlowup.Fluid.PlaneApprox.Basic

/-!
# The Fourier formula on the selected gases

Keep the exact plane formula (3.1) (`eq:lift`) for all packets in
the two series (3.4). The temperature left free for the intermediate
value argument is fixed in all the upper truncations, and the global
continuations in Remark 4 retain the limit of this approximation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open JointLift

/-- A single construction from the transverse plane formula to the
global limits, retaining the actual data of every branch. -/
structure ExactConstruction (e : ℕ → ℝ) (T : ℝ) (u w : Field) (σ : ℕ → ℕ) (ψ : Vel → ℝ)
    (P : Packets) (R : ℕ → ℝ → Gas) (F G : Bool → ℕ → Gas) (L : ℕ → Gas) : Prop
    extends GlobalWitnesses e T u w σ ψ P R F G L where
  /-- The Knudsen numbers are strictly decreasing to zero. -/
  diagonal : Selection e T u w
  /-- The same packet fields have compact frequency support, the
  transverse transform identity and all the generator estimates. -/
  packets : ∀ j, PlaneApprox.Exact (P.P j)

variable {T : ℝ} {u w : Field} {e : ℕ → ℝ} {σ : ℕ → ℕ} {ψ : Vel → ℝ} {P : Packets}
    {R : ℕ → ℝ → Gas} {F G : Bool → ℕ → Gas} {L : ℕ → Gas}

/-- The actual gases determining the three limits on the common subsequence. -/
theorem ExactConstruction.global (h : ExactConstruction e T u w σ ψ P R F G L) :
    GlobalSelection e T u w σ :=
  h.toGlobalWitnesses.global_selection h.diagonal

/-- Each shell of the selected series uses (3.1) at its own velocity
scale, with the factor one half in the positivity comparison. -/
theorem ExactConstruction.shell_formula (h : ExactConstruction e T u w σ ψ P R F G L)
    (b : Bool) (n : ℕ) :
    ∃ a δ N, SelectedDatum (e n) T u ψ P n (R n) b (F b n) a δ N ∧
      SelectedDatum (e n) T u ψ P n (R n) b (G b n) a δ N ∧
      ∀ j : ℕ,
        let m := N+j
        radius m ∈ scaleRange T ∧
        (∀ k z, spatialTransform ((P.P m).A (speed m)) k z =
          planeFormula (P.P m).U (speed m) k z) ∧
        ∀ y z, |(P.P m).A (speed m) (y,z)| ≤ correction (exponent b) m (y,z) / 2 := by
  obtain ⟨a,δ,N,hd,hg⟩ := h.toGlobalWitnesses.singular_data b n
  have hk := hd.truncations.1
  exact ⟨a,δ,N,hd,hg,fun j => ⟨hk.scales j,
    fun k z => ((h.packets _).identity _ (hk.valid j) k z).2,hk.domination j⟩⟩

/-- Pass the property of the right inverse through both diagonal choices.
The packet approximation precedes all choices of Knudsen numbers,
temperature parameters and subsequences. -/
theorem construction_of_approximation (hinv : ApproximationIn PlaneApprox.Exact)
    (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    ∃ e σ ψ P R F G L, ExactConstruction e T u w σ ψ P R F G L := by
  obtain ⟨ψ,hψ⟩ := Thermal.seed_exists
  obtain ⟨P,hp,hS,he⟩ := exists_slow_packets_in hinv hT hw
  obtain ⟨e,hs,h⟩ := selection_with hT hu hw hψ hS hp
  obtain ⟨σ,R,F,G,L,_,hg⟩ := hs.global_selection_with hT hu hψ hS hp h
  exact ⟨e,σ,ψ,P,R,F,G,L,hg,hs,he⟩

end BoltzmannBlowup.Fluid.GaussianPulse
