module

public import Boltzmann.Theorem.Family
public import Boltzmann.Limit.InitialData

/-!
# A common construction for Theorem 1 and the Schwartz corollary

The indices are pairs consisting of a small positive amplitude and an
optional velocity cutoff radius R ≥ 2. The smallness range is independent
of the radius, and taking no cutoff gives exactly (1.2).

Equation (1.2) (`eq:data`). See `AllOrders.profiles` and `Cutoff.allOrders`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set
open scoped ContDiff

/-- Uniform a priori estimates at all orders for any fixed family of
initial word constants. This is the assertion of §4 used below. -/
def AllOrders (p γ s : ℝ) {N : Bool} (L : AngularLaw s N) : Prop :=
  ∀ U : WordConstants, (∀ I, 0 < U I) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ UniformEstimates p γ s L U ε₀

/-- Indices of the two families, with threshold r. -/
abbrev ProfileIndex (r : ℝ) := Ioc (0 : ℝ) r × Option (Ici (2 : ℝ))

namespace ProfileIndex
variable {r : ℝ}

/-- Amplitude of the initial datum. -/
def amplitude (a : ProfileIndex r) : ℝ := a.1

/-- The time-dependent free profile. -/
def reference (p : ℝ) (a : ProfileIndex r) : Gas :=
  match a.2 with
  | none => free p a.amplitude
  | some R => truncated p a.amplitude R

/-- The free profiles are jointly smooth. -/
theorem smooth (p : ℝ) (a : ProfileIndex r) :
    ContDiff ℝ ∞ (Fast.jointGas (a.reference p)) := by
  unfold reference
  split
  · exact (contDiff_omega_iff_analyticOnNhd.mpr (free_analytic _ _)).of_le (by simp)
  · exact (contDiff_omega_iff_analyticOnNhd.mpr (truncated_analytic _ _ _)).of_le (by simp)

/-- Both profiles are constant on straight free trajectories. -/
theorem flow (p : ℝ) (a : ProfileIndex r) (t : ℝ) (y v : Vel) :
    a.reference p t (y + t • v) v = a.reference p 0 y v := by
  unfold reference
  cases a.2
  · exact free_line_eq _ _ _ _ _
  · exact truncated_line_eq _ _ _ _ _ _

end ProfileIndex

open ProfileIndex

/-- The common family of exact limits, before the further restrictions
on amplitude used for positivity, uniqueness and the blow-up estimate. -/
theorem AllOrders.profiles {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}
    (hu : AllOrders p γ s L) (hp : Parameters p γ s N) :
    ∃ r : ℝ, 0 < r ∧ ∃ F φ f, Constructed p γ s L
      (@amplitude r) (reference p) F φ f := by
  obtain ⟨U, hU, hw⟩ := weightedData_exists hp.p_gt
  obtain ⟨ε₀, hε₀, he⟩ := hu U hU
  let r := min 1 ε₀
  have hs (a : ProfileIndex r) : a.amplitude ∈ Ioc (0 : ℝ) 1 :=
    ⟨a.1.property.1, a.1.property.2.trans (min_le_left _ _)⟩
  have hg (a : ProfileIndex r) : WeightedData p a.amplitude U (a.reference p 0) := by
    have ha := hw a.amplitude (hs a).1
    unfold reference
    cases a.2
    · exact ha.1
    · rename_i R
      exact ha.2 R (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) R.property)
  exact ⟨r, lt_min one_pos hε₀, he.construct hp hs
    (fun a => a.1.property.2.trans (min_le_right _ _)) hg (smooth p) (flow p)⟩

/-- The uniform a priori bounds for all Grad cutoff laws. -/
theorem Cutoff.allOrders {p γ s : ℝ} (hp : Parameters p γ s false)
    (L : AngularLaw s false) : AllOrders p γ s L :=
  fun U _ => Cutoff.uniform hp L U

end Boltzmann
