module

public import BoltzmannBlowup.Focused
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Repeated first-coordinate derivatives before focusing

Theorem 1 (`theo:main`), §2.8 after `eq:difference` (2.10).
The axis used in the difference estimate is a linear map. Composing
with it inserts the first coordinate vector in every slot of the
spatial derivative. Thus the same points witness unboundedness of
the specified partial derivative and of the full operator norm.

Main declarations `iteratedDeriv_firstAxisTrace`,
`FocusingSolution.spatial_partial_unbounded` and
`FocusingSolution.spatial_tensor_unbounded`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace BoltzmannBlowup

/-- The order-`n` derivative of the scalar trace is the repeated first
coordinate partial of the velocity-zero slice at the same point. -/
theorem iteratedDeriv_firstAxisTrace {f : Gas} {t : ℝ}
    (hf : ContDiff ℝ ∞ (fun x : Vel => f t x 0)) (n : ℕ) (r : ℝ) :
    iteratedDeriv n (firstAxisTrace f t) r =
      iteratedFDeriv ℝ n (fun x : Vel => f t x 0) (EuclideanSpace.single (0 : Fin 3) r)
        (fun _ => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  let A : ℝ →L[ℝ] Vel :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hA (s : ℝ) : A s = EuclideanSpace.single (0 : Fin 3) s := by
    unfold A
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    ext i
    simp only [EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split <;> simp
  have htrace : firstAxisTrace f t = (fun x : Vel => f t x 0) ∘ A := by
    funext s
    simp only [firstAxisTrace, Function.comp_apply, hA]
  rw [htrace, iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_right hf r (i := n) (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [hA]

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- The partial ∂ₓ₁ᵐ from Theorem 1 is unbounded at zero velocity in
every space-time neighbourhood of the focus, approached from below. -/
theorem FocusingSolution.spatial_partial_unbounded (hf : FocusingSolution k d f) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ x : Vel, ‖x‖ < δ ∧
        M < |iteratedFDeriv ℝ (differenceOrder k) (fun x : Vel => f t x 0) x
          (fun _ => EuclideanSpace.single (0 : Fin 3) (1 : ℝ))| := by
  intro δ hδ M
  obtain ⟨t, ht, ht₀, r, hr, hM⟩ := hf.spatial δ hδ M
  have hp : ContDiff ℝ ∞ (fun x : Vel => (x, (0 : Vel))) := contDiff_id.prodMk contDiff_const
  have hs : ContDiff ℝ ∞ (fun x : Vel => f t x 0) :=
    (phase_slice_smooth hf.smooth (show t ∈ Ico (0 : ℝ) 1 from ⟨ht₀.le, ht.2⟩)).comp hp
  rw [iteratedDeriv_firstAxisTrace (f := f) (t := t) hs] at hM
  refine ⟨t, ht, ht₀, EuclideanSpace.single (0 : Fin 3) r, ?_, hM⟩
  simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs] using hr

/-- The full spatial derivative of order `differenceOrder k` is also
unbounded in operator norm on every such neighbourhood. -/
theorem FocusingSolution.spatial_tensor_unbounded (hf : FocusingSolution k d f) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ x : Vel, ‖x‖ < δ ∧
        M < ‖iteratedFDeriv ℝ (differenceOrder k) (fun x : Vel => f t x 0) x‖ := by
  intro δ hδ M
  obtain ⟨t, ht, ht₀, x, hx, hM⟩ := hf.spatial_partial_unbounded δ hδ M
  refine ⟨t, ht, ht₀, x, hx, hM.trans_le ?_⟩
  simpa [EuclideanSpace.single, Real.norm_eq_abs] using
    (iteratedFDeriv ℝ (differenceOrder k) (fun y : Vel => f t y 0) x).le_opNorm
      (fun _ => EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

end BoltzmannBlowup
