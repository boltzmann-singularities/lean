module

public import Landau.Singularity.Convolution
public import Landau.Data.LocalG

/-!
# Growth of unscaled derivatives of the diffusion coefficients

The estimates preceding `eq:fine` in §4.4 follow by using the two
parts of `eq:crude` separately in the convolution. The term containing
the incoming width contributes Hⱼ*. The term containing no width
uses the undifferentiated Coulomb estimate. Pure Z derivatives only
need the latter. `convolution_word` estimates the actual integral
before the identification with derivatives of the matrix.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

/-- A common coefficient for zero, one or two spatial derivatives on
a matrix entry. All dependence on the order of the word is explicit. -/
def coeffConst (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  localGConst C n * (32 * π + baseCost)

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- The coefficient is nonnegative at every order. -/
theorem coeffConst_nonneg (hg : Controlled ε C g) (n : ℕ) : 0 ≤ coeffConst C n :=
  mul_nonneg (localGConst_nonneg hg n) (add_nonneg (by positivity) baseCost_pos.le)

/-- Estimate for the coefficient integral with any number of Z and
at most two unscaled spatial derivatives. -/
theorem convolution_word (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (i j : Fin 3) :
    |∫ u, K u i j * mixed I 1 (g t) (shift (1 - t) q u)| ≤
      coeffConst C n * coeffRate (wCount I) (1 - t) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hl := zero_lt_one.trans_le (Kernel.one_le_Lambda hs)
  have hc := localGConst_nonneg hg n
  have hm := (Bernstein.mixed_smooth I 1 (hg.smooth t ht)).continuous.measurable
  by_cases he : wCount I = 0
  · have h (z : Phase) : |mixed I 1 (g t) z| ≤ P z.1 z.2 *
        (0 * D (bracket z.2) ^ 1 + localGConst C n) := by
      rw [zero_mul, zero_add, mul_comm]
      simpa only [localGrowth, he, ↓reduceIte, mul_one] using
        hg.local_g I ht z
    refine (entry_convolution hs q (by decide : (1 : ℕ) ∈ Icc 1 3) le_rfl hc hm h i j).2.trans ?_
    simp only [coeffConst, he, coeffRate, ↓reduceIte, zero_mul, zero_add]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc) hl.le
  · let B := ((1 - t) ^ (wCount I - 1))⁻¹ * Lambda (1 - t) ^ 2
    have hb : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.1.le _)) (sq_nonneg _)
    have h (z : Phase) : |mixed I 1 (g t) z| ≤ P z.1 z.2 *
        (localGConst C n * D (bracket z.2) ^ wCount I + localGConst C n * B) := by
      refine (hg.local_g I ht z).trans_eq ?_
      rw [localGrowth, ite_eq_right he]
      unfold B
      ring
    have hj : wCount I ∈ Icc (1 : ℕ) 2 := ⟨Nat.one_le_iff_ne_zero.mpr he, hI⟩
    refine (entry_convolution hs q ⟨hj.1, hI.trans (by decide : 2 ≤ 3)⟩ hc
      (mul_nonneg hc hb) hm h i j).2.trans ?_
    obtain ⟨h₁,h₂⟩ := coeffRate_controls hs hj
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 32 * π by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ baseCost_pos.le
    convert mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hc using 1 <;>
      dsimp only [B, coeffConst] <;> ring

end Landau.Singularity
