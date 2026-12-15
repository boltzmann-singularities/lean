module

public import BoltzmannBlowup.Fluid.ExactRegular.Basic
public import BoltzmannBlowup.Fluid.Pressure.Coordinates

/-!
# Initial comparison with the corrected profile

For `eq:approx`, the exact local Maxwellian fluctuation and the
corrected approximate solution each differ from the leading term by
order ε in the spatial derivative norms. Taking their difference
gives the initial error needed in the energy comparison.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular
open Energy

variable {ε S V D a t : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {d : Gas}

/-- The leading thermal mode has smooth spatial slices on the closed slab. -/
theorem leading_smooth (hu : HydroSolution S U p) (hh : Heat S U θ)
    (ht : t ∈ Icc 0 S) (a : ℝ) (v : Vel) :
    ContDiff ℝ ∞ (fun x => leading U θ a t x v) := by
  have hv : ContDiff ℝ ∞ (U t) := contDiff_euclidean.mpr fun i => (hu.velocity i).smooth t ht
  exact contDiff_const.mul ((contDiff_const.inner ℝ hv).add
    (contDiff_const.mul (contDiff_const.mul (hh.smooth t ht))))

private theorem jet_difference {f g r : Vel → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hr : ContDiff ℝ ∞ r)
    (l : List (Fin 3)) (x : Vel) :
    xDeriv l (f-g) x ^ 2 ≤ 2 * (xDeriv l (f-r) x ^ 2 + xDeriv l (g-r) x ^ 2) := by
  rw [Pressure.jet_sub hf hg, Pressure.jet_sub hf hr, Pressure.jet_sub hg hr]
  simp only [Pi.sub_apply]
  nlinarith only [sq_nonneg (xDeriv l f x + xDeriv l g x - 2 * xDeriv l r x)]

/-- Difference of the initial errors with the same leading mode. -/
theorem SmallInitial.comparison {A : Gas} {B : ℝ}
    (ha : a ∈ parameters ε) (hS : 0 ≤ S)
    (hu : HydroSolution S U p) (hh : Heat S U θ) (hp : PositiveData ε d)
    (hA : Controlled S A B)
    (hd : SmallInitial (D * ε^2) (d a) (leading U θ a 0))
    (hr : SmallInitial (V * ε^2) (A 0) (leading U θ a 0)) :
    InitialError (2 * (D + V) * ε^2) (d a) (A 0) := by
  intro l hl
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS⟩
  obtain ⟨hi,he⟩ := hd l hl
  obtain ⟨hj,hf⟩ := hr l hl
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul 2) (.of_forall fun z => ?_)).trans ?_
  · have hs : ContDiff ℝ ∞ (fun x => d a x z.2) :=
      (hp.smooth a ha).comp (show ContDiff ℝ ∞ (fun x : Vel => (x,z.2)) by fun_prop)
    exact jet_difference hs (hA.smooth 0 h₀ z.2) (leading_smooth hu hh h₀ a z.2) l z.1
  rw [integral_const_mul, integral_add' hi hj]
  linarith only [he,hf]

end BoltzmannBlowup.Fluid.Thermal
