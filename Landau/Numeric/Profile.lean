module

public import Landau.Bernstein.Contraction
public import Landau.Construction.Profile
public import Landau.Diffusion.Positivity
public import Landau.Numeric.Kernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A numerical constant for the relative error (1.3)

In §4.1 only the undifferentiated equation is needed for (1.3).
We bound it using the second-order norm directly, keeping all the
higher-order constants out of the final profile bound.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau.Numeric
open Bernstein

/-- At order zero, (3.2) follows from (2.4) with a numerical constant
times the square of the order-two bound. -/
theorem rhs_zero {ε s N : ℝ} {u : Phase → ℝ} (he : 0 ≤ ε) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hu : ContDiff ℝ ∞ u) (hn : NormBound 2 s N u) (q : Phase) :
    |movingRhs ε s u q| ≤ (10 ^ 12 * N ^ 2) * ε * P q.1 q.2 * Rate s q.2 := by
  have hN := hn.nonneg
  have hp := P_pos q.1 q.2
  have hr : P q.1 q.2 ≤ Rate s q.2 := initial_le_rate hs q
  have hb (i j : Fin 3) :
      |diffusion s u q i j| * lam s q.1 q.2 ^ 2 ≤
        (N * kernelConstant) * lam s q.1 q.2 ^ 0 * Rate s q.2 := by
    refine (mul_le_mul_of_nonneg_right
      (abs_diffusion_le hs.1 hu.continuous.measurable hn q i j) (sq_nonneg _)).trans ?_
    rw [pow_zero, mul_one, mul_assoc, mul_comm (potential _ _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (kernel_rate_le hs _ _) hN
  have hd : |diffuse s (diffusion s u q) u q| ≤
      36 * (N * kernelConstant) * N * P q.1 q.2 * Rate s q.2 := by
    simpa [pWeight, weight, wCount] using
      diffuse_mixed_le (n := 0) Fin.elim0 0 hs.1.le hN hu hn hb
  have hf : |8 * Real.pi * u q ^ 2| ≤ 8 * Real.pi * (N ^ 2 * (P q.1 q.2 * Rate s q.2)) := by
    rw [abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sq_le_sq.mpr ((hn.zero q).trans (le_abs_self _))).trans ?_
    rw [mul_pow, sq (P _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hp.le) (sq_nonneg _)
  have hk : 36 * kernelConstant + 8 * Real.pi ≤ 10 ^ 12 := by
    linarith only [kernelConstant_le, Real.pi_lt_four]
  have hR := hp.trans_le hr
  rw [movingRhs, abs_mul, abs_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hd hf)) he).trans ?_
  calc
    _ = (36 * kernelConstant + 8 * Real.pi) * (N ^ 2 * ε * P q.1 q.2 * Rate s q.2) := by ring
    _ ≤ 10 ^ 12 * (N ^ 2 * ε * P q.1 q.2 * Rate s q.2) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

variable {ε N : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- A numerical version of (1.3) requiring only the order-two estimate
for the solution. The time integral of the scalar majorant is at most three. -/
theorem profile (hg : Controlled ε C g)
    (hn : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) N (g t)) :
    ProfileBound ε (3 * (10 ^ 12 * N ^ 2)) (physical ε g) := by
  intro t ht x v
  let q : Phase := (x + (1 - t) • v, v)
  let A := (10 ^ 12 * N ^ 2) * ε * P q.1 q.2
  let E := A * bracket q.2 ^ (-(1 / 2 : ℝ))
  have hp := P_pos q.1 q.2
  have he := hg.pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : 0 ≤ E := mul_nonneg hA (Real.rpow_nonneg (bracket_pos _).le _)
  have h : |g t q - g 0 q| ≤ E * rateTime t - E * rateTime 0 := by
    refine abs_sub_le_of_deriv_bound (convex_Ico (0 : ℝ) 1)
      (f := fun r => g r q) (g := fun r => E * rateTime r)
      (df := fun r => movingRhs ε (1 - r) (g r) q)
      (dg := fun r => E * (1 + (1 - r) ^ (-(1 / 2 : ℝ))))
      (fun _ hr => hg.equation hr q)
      (fun _ hr => ((rateTime_deriv hr.2).const_mul E).hasDerivWithinAt)
      ?_ ⟨le_rfl, zero_lt_one⟩ ht ht.1
    intro r hr
    have hs : 1 - r ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hr.2, sub_le_self _ hr.1⟩
    exact (rhs_zero he.le hs (hg.smooth _ hr) (hn _ hr) q).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hA).trans_eq (mul_assoc _ _ _).symm)
  rw [hg.initial_eq, initial, rateTime_zero, mul_zero, sub_zero] at h
  change |ε * g t q / (ε * P q.1 q.2) - 1| ≤ _
  rw [mul_div_mul_left _ _ he.ne', div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (h.trans (mul_le_mul_of_nonneg_left (rateTime_le ht.2.le) hE)).trans_eq
    (by dsimp [E, A, q]; ring)

end Landau.Numeric
