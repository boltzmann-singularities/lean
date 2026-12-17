module

public import Landau.Coefficient.Truncation
public import Landau.Diffusion.Domination
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Moving spatial derivatives off the translated input

Section 2, proof of `eq:coeff`. Constant directions commute, so any W
can be moved to the front of its word. The chain rule writes this W as
minus the derivative in the collision variable and minus a Z. On the
far kernel the first term permits integration by parts with separately
proved integrability of all three products.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real ContDiff

namespace Landau.Coefficient

open Bernstein

/-- Any word with a W can be evaluated with such a factor first. -/
theorem extract_spatial {n : ℕ} (I : Word n) (s : ℝ) {h : Phase → ℝ}
    (hh : ContDiff ℝ ∞ h) (hw : 0 < wCount I) :
    ∃ (l : ℕ) (i : Fin 3) (J : Word l), l + 1 = n ∧ wCount J + 1 = wCount I ∧
      mixed I s h = directional (dir s (true, i)) (mixed J s h) := by
  induction n with
  | zero => simp at hw
  | succ n ih =>
    obtain ⟨⟨b, i⟩, J, rfl⟩ := exists_prepend I
    cases b with
    | true =>
      exact ⟨n, i, J, rfl, by simp [cost, add_comm], mixed_cons _ _ _ hh⟩
    | false =>
      have hJ : 0 < wCount J := by simpa [cost] using hw
      obtain ⟨l, j, R, hl, hw', he⟩ := ih J hJ
      refine ⟨l + 1, j, prepend (false, i) R, by omega, by simpa [cost] using hw', ?_⟩
      rw [mixed_cons _ _ _ hh, he, mixed_cons _ _ _ hh,
        directional_comm _ _ (mixed_smooth R s hh)]

/-- Linear part of the translation u ↦ (y − su, v − u), with the sign removed. -/
def shear (s : ℝ) : Vel →L[ℝ] Phase :=
  (s • ContinuousLinearMap.id ℝ Vel).prod (ContinuousLinearMap.id ℝ Vel)

/-- Differentiating the shift gives the negative velocity direction. -/
theorem shift_deriv (s : ℝ) (q : Phase) (u : Vel) :
    HasFDerivAt (shift s q) (-(shear s)) u :=
  (shear s).hasFDerivAt.const_sub q

/-- The key identity for trading a W for a collision derivative and a Z. -/
theorem shifted_deriv (s : ℝ) (q : Phase) {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (u : Vel) :
    fderiv ℝ (g ∘ shift s q) u (basisVec i) =
      -directional (dir s (true, i)) g (shift s q u) -
        directional (dir s (false, i)) g (shift s q u) := by
  have he : shear s (basisVec i) = dir s (true, i) + dir s (false, i) := by
    simp [shear, dir]
  rw [((hg.differentiable (by simp) (shift s q u)).hasFDerivAt.comp u
    (shift_deriv s q u)).fderiv, ContinuousLinearMap.comp_apply,
    neg_apply, he, map_neg, map_add, directional, directional]
  ring

/-- Pairing a controlled kernel with any translated word is absolutely convergent. -/
theorem DerivativeControl.integrable {k n l : ℕ} {s N b A : ℝ} {h : Phase → ℝ}
    {F : Vel → ℝ} (hF : DerivativeControl l b A F)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h)
    (hn : n ≤ k) (I : Word n) (q : Phase) :
    Integrable (fun u => F u * mixed I s h (shift s q u)) := by
  have hc := (mixed_smooth I s hh).continuous.comp (continuous_shift s q)
  have hi : Integrable (fun u => ‖u‖⁻¹ * mixed I s h (shift s q u)) :=
    hasPotential_mixed hs hh hN hn I q
  refine (hi.abs.const_mul A).mono'
    ((hF.smooth.continuous.mul hc).aestronglyMeasurable) (.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hF.abs_le u) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- An exact integration by parts for one spatial factor in a mixed word. -/
theorem parts_step {k n l : ℕ} {s N b A : ℝ} {h : Phase → ℝ} {F : Vel → ℝ}
    (hF : DerivativeControl (l + 1) b A F)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h)
    (hn : n + 1 ≤ k) (J : Word n) (q : Phase) (i : Fin 3) :
    (∫ u, F u * mixed (prepend (true, i) J) s h (shift s q u)) =
      (∫ u, fderiv ℝ F u (basisVec i) * mixed J s h (shift s q u)) -
      ∫ u, F u * mixed (prepend (false, i) J) s h (shift s q u) := by
  have hJ := mixed_smooth J s hh
  have h₁ := (hF.step i).integrable hs hh hN (Nat.le_of_succ_le hn) J q
  have h₂ := hF.integrable hs hh hN hn (prepend (true, i) J) q
  have h₃ := hF.integrable hs hh hN hn (prepend (false, i) J) q
  have h₄ := hF.integrable hs hh hN (Nat.le_of_succ_le hn) J q
  have he : (fun u => F u * fderiv ℝ (mixed J s h ∘ shift s q) u (basisVec i)) =
      fun u => -(F u * mixed (prepend (true, i) J) s h (shift s q u)) -
        F u * mixed (prepend (false, i) J) s h (shift s q u) := by
    funext u
    rw [shifted_deriv s q hJ, mixed_cons _ _ _ hh, mixed_cons _ _ _ hh]
    ring
  have hfg : Integrable
      (fun u => F u * fderiv ℝ (mixed J s h ∘ shift s q) u (basisVec i)) := by
    rw [he]
    exact h₂.neg.sub h₃
  have hg : Differentiable ℝ (mixed J s h ∘ shift s q) :=
    (hJ.differentiable (by simp)).comp fun u => (shift_deriv s q u).differentiableAt
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := F) (g := mixed J s h ∘ shift s q) (v := basisVec i)
    h₁ hfg h₄ (fun u _ => hF.smooth.differentiable (by simp) u) (fun u _ => hg u)
  have hneg : Integrable (fun u => -(F u * mixed (prepend (true, i) J) s h (shift s q u))) :=
    h₂.neg
  rw [he, integral_sub hneg h₃, integral_neg] at hibp
  simp only [Function.comp_apply] at hibp
  linarith

end Landau.Coefficient
