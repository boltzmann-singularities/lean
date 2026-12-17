module

public import Landau.Numeric.Cutoff
public import Landau.Numeric.Kernel
public import Landau.Coefficient.Quadratic

/-!
# A numerical constant in the one-derivative quadratic estimate

For the low-order part of the Bernstein argument, only sufficiently
large cutoff indices matter. The unit derivative bound of the cutoff
and the scalar kernel constant suffice to evaluate (2.6).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Real ContDiff

namespace Landau.Numeric

/-- A unit-vector version of (2.6) with a single first-order norm bound. -/
theorem cut_coefficient_cs_unit :
    ∀ᶠ n : ℕ in atTop, ∀ {s N : ℝ} {h : Phase → ℝ}, s ∈ Ioc (0 : ℝ) 1 →
      ContDiff ℝ ∞ h → NormBound 1 s N h → (∀ p : Phase, P p.1 p.2 / 2 ≤ h p) →
      ∀ (q : Phase) (d : Direction) (ξ e : Vel), ‖e‖ = 1 →
      |form (matrixMixed ![d] s (cutMatrix (cutoff n) s h) q) ξ e| * lam s q.1 q.2 ≤
        10 ^ 20 * (1 + N) * √(form (cutMatrix (cutoff n) s h q) ξ ξ) *
          √(Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
  have hc : √(2 * kernelConstant) * (1 + 2 * 1) ≤ 10 ^ 20 := by
    have h : √(2 * kernelConstant) ≤ 10 ^ 6 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by linarith [kernelConstant_le])
    linarith
  filter_upwards [cutoff_mixed_bound 1] with n hn
  intro s N h hs hh hN hp q d ξ e he
  have hd := (hn le_rfl ![d] s ⟨hs.1.le, hs.2⟩ q).1
  have hb : |cutoff n q| ≤ 1 := (abs_of_nonneg (cutoff_mem _ _).1).trans_le (cutoff_mem _ _).2
  have hN₀ := hN.nonneg
  have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
  refine (Coefficient.cs_second hs hh hN hp ((cutoff_smooth n).of_le (by simp))
    q hb d hd ξ e he).trans ?_
  gcongr

/-- The component form of (2.6) for use at a derivative maximum. -/
theorem cut_coefficient_cs :
    ∀ᶠ n : ℕ in atTop, ∀ {s N : ℝ} {h : Phase → ℝ},
      s ∈ Ioc (0 : ℝ) 1 → 0 ≤ N → ContDiff ℝ ∞ h → (∀ k : ℕ, ∃ A : ℝ, NormBound k s A h) →
      NormBound 1 s N h → (∀ p : Phase, P p.1 p.2 / 2 ≤ h p) →
      ∀ (q : Phase) (d : Direction) (j : Fin 3) (ξ : Vel),
        |∑ i, mixed ![d] s (fun p => cutMatrix (cutoff n) s h p i j) q * ξ i| * lam s q.1 q.2 ≤
        10 ^ 20 * (1 + N) * √(form (cutMatrix (cutoff n) s h q) ξ ξ) *
          √(Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
  filter_upwards [cut_coefficient_cs_unit] with n hn
  intro s N h hs _ hh _ hN hp q d j ξ
  simpa only [form_basisVec, matrixMixed, Matrix.of_apply] using
    hn hs hh hN hp q d ξ (basisVec j) (norm_basisVec j)

end Landau.Numeric
