module

public import BoltzmannBlowup.Fluid.Lift.API
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Differentiation of the time averages in the lift

For §3, `sec:inverse`, `eq:liftdecay`, the integral in the physical time
variable ranges over the whole line. The lemma `smooth_integral` differentiates
it to all orders given global integrable bounds for the derivatives.
The later applications include simultaneous changes of both phase variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_partial (F : ℝ → E → ℝ)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ n (F p.1) p.2) := by
  induction n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.contDiff.comp hF
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have h : ContDiff ℝ ∞ (Function.uncurry
        (fun (p : ℝ × E) x => iteratedFDeriv ℝ n (F p.1) x)) :=
      ih.comp (show ContDiff ℝ ∞ (fun p : (ℝ × E) × E => (p.1.1, p.2)) by fun_prop)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ).symm.contDiff.comp
      (h.fderiv (n := ∞) contDiff_snd (by simp))

/-- Smoothness and the formula for every derivative of a dominated time average. -/
theorem smooth_integral (F : ℝ → E → ℝ) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (hdom : ∀ n : ℕ, ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ t x, ‖iteratedFDeriv ℝ n (F t) x‖ ≤ b t) :
    ContDiff ℝ ∞ (fun x => ∫ t, F t x) ∧
      ∀ (n : ℕ) x, iteratedFDeriv ℝ n (fun y => ∫ t, F t y) x =
        ∫ t, iteratedFDeriv ℝ n (F t) x := by
  have hcont (n : ℕ) (x : E) : Continuous (fun t => iteratedFDeriv ℝ n (F t) x) :=
    (smooth_partial F hF n).continuous.comp (continuous_id.prodMk continuous_const)
  have hint (n : ℕ) (x : E) : Integrable (fun t => iteratedFDeriv ℝ n (F t) x) := by
    obtain ⟨b, hb, he⟩ := hdom n
    exact hb.mono' (hcont n x).aestronglyMeasurable (ae_of_all _ fun t => he t x)
  have hd (n : ℕ) (x : E) :
      HasFDerivAt (fun y => ∫ t, iteratedFDeriv ℝ n (F t) y)
        (∫ t, fderiv ℝ (iteratedFDeriv ℝ n (F t)) x) x := by
    obtain ⟨b, hb, he⟩ := hdom (n+1)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y t => iteratedFDeriv ℝ n (F t) y)
      (F' := fun y t => fderiv ℝ (iteratedFDeriv ℝ n (F t)) y)
      (s := univ) univ_mem ?_ (hint n x) ?_ ?_ hb ?_
    · exact Eventually.of_forall fun y => (hint n y).aestronglyMeasurable
    · simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ).continuous.comp
        (hcont (n+1) x)).aestronglyMeasurable
    · refine ae_of_all _ fun t y _ => ?_
      rw [norm_fderiv_iteratedFDeriv]
      exact he t y
    · refine ae_of_all _ fun t y _ => ?_
      have hs : ContDiff ℝ ∞ (F t) :=
        hF.comp (show ContDiff ℝ ∞ (fun z : E => (t, z)) by fun_prop)
      exact (hs.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast WithTop.coe_lt_top n) y).hasFDerivAt
  have he (n : ℕ) : iteratedFDeriv ℝ n (fun y => ∫ t, F t y) =
      fun x => ∫ t, iteratedFDeriv ℝ n (F t) x := by
    induction n with
    | zero =>
      funext x
      exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry.integral_comp_comm
        (fun t => F t x)).symm
    | succ n ih =>
      funext x
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hd n x).fderiv]
      exact (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (E := E →L[ℝ] E [×n]→L[ℝ] ℝ)
        (F := E [×(n+1)]→L[ℝ] ℝ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ).symm.toLinearIsometry
        (fun t => fderiv ℝ (iteratedFDeriv ℝ n (F t)) x)).symm
  refine ⟨?_, fun n => congrFun (he n)⟩
  have hdiff (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (fun x => ∫ t, F t x)) := by
    rw [he]
    exact fun x => (hd n x).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ => (hdiff n).continuous, fun n _ => hdiff n⟩

end BoltzmannBlowup.Fluid.Lift
