module

public import Landau.Numeric.Cutoff
public import Landau.Numeric.Partner
public import Landau.Coefficient.Bounds

/-!
# Numerical low-order bounds for the diffusion coefficients

Up to order two the spatial cost on the partner can be absorbed by
the two terms of the strengthened scalar estimate. This gives a
numerical constant directly from the differentiated integral in §2.
For the cutoff coefficient we then apply the product rule after the
cutoff derivatives have become smaller than one.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real ContDiff

namespace Landau.Numeric

/-- For zero, one or two spatial letters, two outgoing factors of the
weight are paid for by the sum of the incoming and outgoing squares. -/
theorem partner_cost {j : ℕ} (hj : j ≤ 2) {a b : ℝ} (ha : 0 ≤ a) :
    a ^ 2 * b ^ j ≤ a ^ j * (a ^ 2 + b ^ 2) := by
  interval_cases j
  · simpa using (le_add_of_nonneg_right (a := a ^ 2) (sq_nonneg b))
  · rw [pow_one, pow_one, sq a, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]) ha
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

/-- The rate estimate for an uncut coefficient with at most two W letters.
Higher Z orders are allowed with no extra loss. -/
theorem coefficient_rate_of_wCount {s N : ℝ} {k n : ℕ} {h : Phase → ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h) (hn : n ≤ k)
    (I : Word n) (hw : wCount I ≤ 2) (q : Phase) (i j : Fin 3) :
    |mixed I s (fun p => diffusion s h p i j) q| * lam s q.1 q.2 ^ 2 ≤
      10 ^ 12 * N * lam s q.1 q.2 ^ wCount I * Rate s q.2 := by
  let a := lam s q.1 q.2
  have ha : 0 ≤ a := zero_le_one.trans (one_le_lam hs.1.le _ _)
  have hm := ((Bernstein.mixed_smooth I s hh).continuous.comp (continuous_shift s q)).measurable
  have hi := (hasPotential_mixed hs hh hN hn I q).entry hm i j
  have h₀ := (coulomb_integrable hs.1 q.1 q.2).const_mul (a ^ 2)
  have h₁ := coulomb_weight_integrable hs.1 q.1 q.2
  have hu := (h₀.add h₁).const_mul (N * a ^ wCount I)
  have hN₀ := hN.nonneg
  rw [mixed_diffusion_finite hs hh hN hn]
  refine (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg _)).trans ?_
  rw [← integral_mul_const]
  refine (integral_mono (hi.abs.mul_const _) hu ?_).trans ?_
  · intro u
    simp only [Function.comp_apply, abs_mul, Pi.add_apply]
    let b := lam s (q.1 - s • u) (q.2 - u)
    have h := mul_le_mul (abs_K_le_inv u i j) (hN hn I (shift s q u))
      (abs_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    calc
      _ = N * coulomb s q.1 q.2 u * (a ^ 2 * b ^ wCount I) := by
        simp only [weight, shift, coulomb, a, b]
        ring
      _ ≤ N * coulomb s q.1 q.2 u * (a ^ wCount I * (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left (partner_cost hw ha)
          (mul_nonneg hN₀ (coulomb_nonneg _ _ _ _))
      _ = _ := by unfold b; ring
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add h₀ h₁, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (kernel_total_rate_le hs q.1 q.2)
      (by positivity : 0 ≤ N * a ^ wCount I)).trans_eq (by unfold a; ring)

/-- Uniform numerical rate estimate for the order-two uncut problem. -/
theorem coefficient_rate (k : ℕ) (hk : k ≤ 2) :
    ∀ s : ℝ, s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |mixed I s (fun p => diffusion s h p i j) q| * lam s q.1 q.2 ^ 2 ≤
        10 ^ 12 * N * lam s q.1 q.2 ^ wCount I * Rate s q.2 := by
  intro s hs h hh N hN n hn I q i j
  exact coefficient_rate_of_wCount hs hh hN hn I ((Bernstein.wCount_le I).trans (hn.trans hk))
    q i j

/-- The rate in (3.2) for the cutoff coefficients at every sufficiently
large index, with a numerical constant independent of the order k ≤ 2. -/
theorem cut_coefficient_rate (k : ℕ) (hk : k ≤ 2) :
    ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |mixed I s (fun p => cutMatrix (cutoff m) s h p i j) q| * lam s q.1 q.2 ^ 2 ≤
        10 ^ 20 * N * lam s q.1 q.2 ^ wCount I * Rate s q.2 := by
  filter_upwards [cutoff_mixed_bound k] with m hm
  intro s hs h hh N hN n hn I q i j
  let a := lam s q.1 q.2
  have ha : 1 ≤ a := one_le_lam hs.1.le _ _
  have ha₀ := zero_lt_one.trans_le ha
  have ha₂ := pow_pos ha₀ 2
  have hf : Coefficient.WordBound n s q a 1 (fun p => cutoff m p ^ 2) := by
    refine ⟨((cutoff_smooth m).pow 2).of_le (by simp), ?_⟩
    intro l hln J
    exact (hm (hln.trans hn) J s ⟨hs.1.le, hs.2⟩ q).2.trans
      (le_mul_of_one_le_right zero_le_one (one_le_pow₀ ha))
  have hg : Coefficient.WordBound n s q a (10 ^ 12 * N * Rate s q.2 / a ^ 2)
      (fun p => diffusion s h p i j) := by
    refine ⟨(diffusion_finite hs hh hN i j).of_le (by exact_mod_cast hn), ?_⟩
    intro l hln J
    rw [div_mul_eq_mul_div, le_div_iff₀ ha₂]
    exact (coefficient_rate k hk s hs h hh N hN (hln.trans hn) J q i j).trans_eq
      (by unfold a; ring)
  have h₂ : 2 ^ n * (10 : ℝ) ^ 12 ≤ 10 ^ 20 := by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (hn.trans hk)) (by positivity : (0 : ℝ) ≤ 10 ^ 12)).trans (by norm_num)
  have hN₀ := hN.nonneg
  have hR : 0 ≤ Rate s q.2 := by
    have hs₀ := hs.1
    have hL := zero_le_one.trans (Kernel.one_le_Lambda hs)
    have hq := bracket_pos q.2
    unfold Rate
    positivity
  refine (mul_le_mul_of_nonneg_right (hf.mul_le hg I) ha₂.le).trans ?_
  calc
    _ = 2 ^ n * (10 : ℝ) ^ 12 * (N * a ^ wCount I * Rate s q.2) := by
      field_simp
    _ ≤ 10 ^ 20 * (N * a ^ wCount I * Rate s q.2) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by unfold a; ring

end Landau.Numeric
