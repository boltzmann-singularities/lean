module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Mixed phase derivatives and their operator norms

In the regularity arguments for the background in §2 (`sec:regular`)
and the perturbation in §5 (`eq:control`), estimates along fixed
lists of directions give pointwise bounds on multilinear maps.
Successive applications of uniform boundedness give one operator norm
bound for the whole family at each order.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.InitialChain

/-- Position and velocity in three dimensions. -/
abbrev Phase := Vel × Vel

/-- A real field on phase space. -/
abbrev Scalar := Phase → ℝ

/-- Iterated partial derivatives along any fixed list of phase directions. -/
def mixed (f : Scalar) : List Phase → Scalar
  | [] => f
  | h :: hs => fun z => lineDeriv ℝ (mixed f hs) z h

/-- Banach–Steinhaus applied successively in each variable. -/
theorem uniform_norm_family {I : Type*} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A]
    {j : ℕ}
    (T : I → ContinuousMultilinearMap ℝ (fun _ : Fin j => A) ℝ)
    (hT : ∀ u : Fin j → A, ∃ C : ℝ, ∀ z, ‖T z u‖ ≤ C) :
    ∃ C : ℝ, ∀ z, ‖T z‖ ≤ C := by
  induction j with
  | zero =>
    obtain ⟨C, hc⟩ := hT 0
    exact ⟨C, fun z => by simpa only [ContinuousMultilinearMap.fin0_apply_norm] using hc z⟩
  | succ j ih =>
    have hb : ∀ p : A, ∃ C : ℝ, ∀ z, ‖(T z).curryLeft p‖ ≤ C := by
      intro p
      exact ih (fun z => (T z).curryLeft p) (fun u => hT (Fin.cons p u))
    obtain ⟨C, hc⟩ := banach_steinhaus (g := fun z => (T z).curryLeft) hb
    exact ⟨C, fun z => by simpa only [ContinuousMultilinearMap.curryLeft_norm] using hc z⟩

end BoltzmannBlowup.InitialChain
