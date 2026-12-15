module

public import BoltzmannBlowup.Fluid.Energy.Chain
public import BoltzmannBlowup.Fluid.Regular.Gamma
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the collision integral

In `sec:regular` each spatial derivative can be passed under the
collision integral, with the integrable partner Maxwellian giving a
majorant uniform along the differentiating line. `gamma_derivative`
proves the bilinear product rule with explicit hypotheses on the
functions of one parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

private theorem term_derivative {f f' g g' : ℝ → Vel → ℝ} {s : ℝ}
    (hf : ∀ v, HasDerivAt (fun u => f u v) (f' s v) s)
    (hg : ∀ v, HasDerivAt (fun u => g u v) (g' s v) s)
    (v : Vel) (p : CollisionSpace) :
    HasDerivAt (fun u => gammaTerm (f u) (g u) v p)
      (gammaTerm (f' s) (g s) v p + gammaTerm (f s) (g' s) v p) s := by
  let v' := postV v p.1 p.2
  let w' := postW v p.1 p.2
  have h := (((((hf v').mul (hg w')).add ((hg v').mul (hf w'))).div_const 2).sub
    ((((hf v).mul (hg p.1)).add ((hg v).mul (hf p.1))).div_const 2)).const_mul (sqrtM p.1)
  refine h.congr_deriv ?_
  unfold gammaTerm QplusTerm
  dsimp [v', w']
  ring

/-- Differentiation of a bilinear collision along a scalar parameter.
Both factors and both derivatives are bounded and continuous in velocity. -/
theorem gamma_derivative {f f' g g' : ℝ → Vel → ℝ} {A A' B B' : ℝ}
    (hfc : ∀ s, Continuous (f s)) (hfc' : ∀ s, Continuous (f' s))
    (hgc : ∀ s, Continuous (g s)) (hgc' : ∀ s, Continuous (g' s))
    (hf : ∀ s v, |f s v| ≤ A) (hf' : ∀ s v, |f' s v| ≤ A')
    (hg : ∀ s v, |g s v| ≤ B) (hg' : ∀ s v, |g' s v| ≤ B')
    (hdf : ∀ s v, HasDerivAt (fun u => f u v) (f' s v) s)
    (hdg : ∀ s v, HasDerivAt (fun u => g u v) (g' s v) s) (s : ℝ) (v : Vel) :
    HasDerivAt (fun u => Γ (f u) (g u) v)
      (Γ (f' s) (g s) v + Γ (f s) (g' s) v) s := by
  let D := fun u p => gammaTerm (f' u) (g u) v p + gammaTerm (f u) (g' u) v p
  have h₀ (u) := integrable_gammaTerm (hfc u) (hgc u) (hf u) (hg u) v
  have h₁ (u) := integrable_gammaTerm (hfc' u) (hgc u) (hf' u) (hg u) v
  have h₂ (u) := integrable_gammaTerm (hfc u) (hgc' u) (hf u) (hg' u) v
  have hi : Integrable (D s) collisionMeasure := (h₁ s).add (h₂ s)
  unfold Γ
  rw [← integral_add (h₁ s) (h₂ s)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => gammaTerm (f u) (g u) v) (F' := D) univ_mem
    (Eventually.of_forall fun u => (h₀ u).aestronglyMeasurable)
    (h₀ s) hi.aestronglyMeasurable ?_
    (partner_integrable.const_mul (2 * A' * B + 2 * A * B')) ?_).2
  · refine ae_of_all _ fun p u _ => ?_
    rw [Real.norm_eq_abs, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (gammaTerm_abs_le (hf' u) (hg u) _ _) (gammaTerm_abs_le (hf u) (hg' u) _ _))
  · exact ae_of_all _ fun p u _ => term_derivative (hdf u) (hdg u) v p

end BoltzmannBlowup.Fluid.Energy
