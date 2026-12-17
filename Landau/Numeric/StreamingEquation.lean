module

public import Landau.Numeric.Main
public import Landau.Numeric.RootPotential
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical estimates for the first unscaled spatial derivative

Section 4.4 estimates the time derivative with the help of higher norms.
For the streaming corollary to Theorem 1 we instead keep the leading
second-order operator acting on the first derivative F. At a maximum of
F² − b P it costs only a multiple of the incoming diffusion. This avoids
putting a numerical bound on any third derivative of the solution.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped ContDiff
namespace Landau.Numeric.Streaming
open Bernstein Singularity

variable {s r t ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
  {F G : Phase → ℝ} {q : Phase}

private theorem first_mul (I : Word 1) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (q : Phase) :
    mixed I 1 (fun p => F p * G p) q =
      F q * mixed I 1 G q + mixed I 1 F q * G q := by
  have hi : I = ![I 0] := by funext i; fin_cases i; rfl
  rw [hi]
  simp only [mixed_single, directional,
    fderiv_fun_mul (hF.differentiable (by simp) q) (hG.differentiable (by simp) q),
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- Equation for one fixed unscaled derivative, with the same principal
matrix as the original equation. -/
theorem first_rhs (hg : Controlled ε C g) (I : Word 1) (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    mixed I 1 (movingRhs ε (1 - t) (g t)) q =
      ε * (diffuse (1 - t) (diffusion (1 - t) (g t) q) (mixed I 1 (g t)) q +
        diffuse (1 - t) (diffusion (1 - t) (mixed I 1 (g t)) q) (g t) q +
        16 * π * g t q * mixed I 1 (g t) q) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have ha (i j : Fin 3) :
      mixed I 1 (fun p => diffusion (1 - t) (g t) p i j *
        Y2 (1 - t) (g t) i j p) q =
      diffusion (1 - t) (g t) q i j * Y2 (1 - t) (mixed I 1 (g t)) i j q +
      diffusion (1 - t) (mixed I 1 (g t)) q i j * Y2 (1 - t) (g t) i j q := by
    rw [first_mul I (smooth_A hg ht i j) (smooth_Y2 (hg.smooth _ ht) _ i j),
      mixed_Y2 I _ (hg.smooth _ ht), mixed_diffusion_at hs (hg.smooth _ ht)
        (fun k => ⟨C k, hg.norm k _ ht⟩)]
    rfl
  rw [mixed_rhs hg I ht, first_mul I (hg.smooth _ ht) (hg.smooth _ ht)]
  simp only [ha, Finset.sum_add_distrib]
  unfold diffuse Y2
  ring

/-- The matrix obtained from any function dominated by r √P. -/
theorem root_diffusion (hs : 0 < s) (hr : 0 ≤ r)
    (hF : ∀ p : Phase, |F p| ≤ r * √(P p.1 p.2)) (q : Phase) (i j : Fin 3) :
    |diffusion s F q i j| ≤ r * (100 * s ^ (-(1 / 2 : ℝ))) := by
  have h := (root_potential hs q.1 q.2).mul hr
  rw [diffusion, Matrix.of_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h.integrable (.of_forall fun u => ?_)).trans h.le
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_K_le_inv u i j) (hF (shift s q u)) (abs_nonneg _)
    (inv_nonneg.mpr (norm_nonneg _))).trans_eq (mul_left_comm _ _ _)

/-- The integrable rate of the only source terms involving a Hessian.
In the region sD ≤ 1 the local velocity cost λ is at most two. -/
theorem root_diffuse (hs : 0 < s) (hr : 0 ≤ r)
    (hF : ∀ p : Phase, |F p| ≤ r * √(P p.1 p.2))
    (hG : ContDiff ℝ ∞ G) (hn : NormBound 2 s (10 ^ 13) G)
    (hq : s * D (bracket q.2) ≤ 1) :
    |diffuse s (diffusion s F q) G q| ≤
      10 ^ 18 * r * (P q.1 q.2 * (1 + s ^ (-(1 / 2 : ℝ)))) := by
  have hp := P_pos q.1 q.2
  have hl : lam s q.1 q.2 ≤ 2 := by
    unfold lam
    linarith only [hq, mul_le_mul_of_nonneg_left (zeta_le_D q.1 q.2) hs.le]
  have hl' := pow_le_pow_left₀ (zero_le_one.trans (one_le_lam hs.le q.1 q.2)) hl 2
  have ha (i j : Fin 3) :
      |diffusion s F q i j| * lam s q.1 q.2 ^ 2 ≤
        r * (100 * s ^ (-(1 / 2 : ℝ))) * 2 ^ 2 :=
    mul_le_mul (root_diffusion hs hr hF q i j) hl' (sq_nonneg _) (by positivity)
  have hb (i j : Fin 3) :
      |fderiv ℝ (fderiv ℝ G) q (yDir s i) (yDir s j)| ≤
        4 * 10 ^ 13 * P q.1 q.2 * lam s q.1 q.2 ^ 2 := by
    simpa only [mixed_zero, pWeight, weight, wCount_empty, pow_zero, mul_one] using
      abs_hessian_mixed_le (n := 0) Fin.elim0 hs.le (by positivity) hG hn q i j
  refine (diffuse_le (by positivity) ha hb).trans ?_
  have h : 0 ≤ r * P q.1 q.2 * s ^ (-(1 / 2 : ℝ)) := by positivity
  linarith only [h, mul_nonneg hr hp.le]

private theorem diffuse_sub_mul (s b : ℝ) (A : Mat)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (q : Phase) :
    diffuse s A (fun p => F p - b * G p) q = diffuse s A F q - b * diffuse s A G q := by
  have hd : iteratedFDeriv ℝ 2 (fun p => F p - b * G p) q =
      iteratedFDeriv ℝ 2 F q - b • iteratedFDeriv ℝ 2 G q := by
    rw [fun_iteratedFDeriv_sub_apply (hF.contDiffAt.of_le (by simp))
      ((contDiff_const.mul hG).contDiffAt.of_le (by simp))]
    rw [show (fun p => b * G p) = b • G from rfl,
      iteratedFDeriv_const_smul_apply (a := b) (hG.contDiffAt.of_le (by simp))]
  have hh (v w : Phase) : fderiv ℝ (fderiv ℝ (fun p => F p - b * G p)) q v w =
      fderiv ℝ (fderiv ℝ F) q v w - b * fderiv ℝ (fderiv ℝ G) q v w := by
    simpa [iteratedFDeriv_two_apply] using
      congrArg (fun f : Phase [×2]→L[ℝ] ℝ => f ![v,w]) hd
  simp only [diffuse, hh, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- At a spatial maximum, diffusion of the squared derivative controls
its principal term with no bound on the third derivatives. -/
theorem diffuse_contact {b : ℝ} {A : Mat} (hA : A.PosSemidef)
    (s : ℝ) (hF : ContDiff ℝ ∞ F)
    (hm : ∀ p, F p ^ 2 - b * initial p ≤ F q ^ 2 - b * initial q) :
    2 * F q * diffuse s A F q ≤ b * diffuse s A initial q := by
  have h₂ := hF.pow 2
  have hu := h₂.sub ((contDiff_const (c := b)).mul initial_smooth)
  have hh := diffuse_nonpos_of_max hA s (hu.of_le (by simp)) hm
  rw [diffuse_sub_mul _ _ _ h₂ initial_smooth,
    diffuse_sq hA _ (hF.of_le (by simp))] at hh
  linarith only [hh, form_nonneg hA (yGrad s F q)]

end Landau.Numeric.Streaming
