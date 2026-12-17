module

public import Landau.Coefficient.Quotient

/-!
# Differentiating a cutoff matrix under a first-order bound

In the first line of `eq:CS`, the derivative of χ² contributes one
undifferentiated χ factor. Keeping the absolute value of that factor
outside gives the square root of the true diffusion quadratic form
also where χ vanishes. The second term contains the quotient integral
from the manuscript.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff Real

namespace Landau

/-- Differentiate a matrix field entrywise along a word of Z and W directions. -/
def matrixMixed {n : ℕ} (I : Word n) (s : ℝ) (A : Phase → Mat) (q : Phase) : Mat :=
  Matrix.of fun i j => mixed I s (fun p => A p i j) q

namespace Coefficient

variable {s N : ℝ} {h χ : Phase → ℝ}

/-- Matrix derivative at first order. The only weighted input bound is through
order one, even for the differentiation under the integral. -/
theorem matrixMixed_diffusion (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hN : NormBound 1 s N h) (q : Phase) (d : Direction) :
    matrixMixed ![d] s (diffusion s h) q = diffusion s (mixed ![d] s h) q := by
  ext i j
  exact mixed_diffusion_finite hs hh hN le_rfl ![d] q i j

/-- Matrix form of the product rule, with the common factor χ displayed. -/
theorem matrixMixed_cut (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hN : NormBound 1 s N h) (hχ : ContDiff ℝ 1 χ) (q : Phase) (d : Direction) :
    matrixMixed ![d] s (cutMatrix χ s h) q =
      χ q • (χ q • diffusion s (mixed ![d] s h) q +
        (2 * mixed ![d] s χ q) • diffusion s h q) := by
  rw [← matrixMixed_diffusion hs hh hN]
  ext i j
  have hd := (diffusion_finite hs hh hN i j).differentiable (by simp) q
  have hc := hχ.differentiable one_ne_zero q
  simp only [matrixMixed, Matrix.of_apply, cutMatrix, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Bernstein.mixed_single, Bernstein.directional]
  rw [fderiv_fun_mul (c := fun p => χ p ^ 2) (hc.pow 2) hd, fderiv_fun_pow 2 hc]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    show 2 - 1 = (1 : ℕ) by rfl, pow_one]
  ring

/-- Additivity of the matrix pairing in the matrix argument. -/
theorem form_add (A B : Mat) (ξ e : Vel) :
    form (A + B) ξ e = form A ξ e + form B ξ e := by
  simp only [form, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Control of the term where the derivative falls on the cutoff. -/
theorem form_background (hs : 0 < s) (hh : Measurable h) (hN : NormBound 1 s N h)
    (hp : 0 ≤ h) (q : Phase) (ξ e : Vel) (he : ‖e‖ = 1) :
    |form (diffusion s h q) ξ e| ≤
      √(form (diffusion s h q) ξ ξ) * (√N * √(potential s q.1 q.2)) := by
  have hd := form_diffusion_le hs hh hN hp q e
  rw [he, one_pow, mul_one] at hd
  rw [← Real.sqrt_mul hN.nonneg]
  exact (abs_form_le (diffusion_posSemidef hs hh hN hp q) ξ e).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _))

/-- The first inequality of `eq:CS`, with constants including the cutoff cost
and the actual integral of (dh)²/h. -/
theorem cs_first (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound 1 s N h)
    (hp : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p) (hχ : ContDiff ℝ 1 χ)
    (q : Phase) (hc : |χ q| ≤ 1) (d : Direction) (ξ e : Vel) (he : ‖e‖ = 1) :
    |form (matrixMixed ![d] s (cutMatrix χ s h) q) ξ e| ≤
      √(form (cutMatrix χ s h q) ξ ξ) *
        (2 * |mixed ![d] s χ q| * √N * √(potential s q.1 q.2) +
          √(∫ u, quotient s q h (mixed ![d] s h) u)) := by
  have hm := hh.continuous.measurable
  have fm := (Bernstein.mixed_smooth ![d] s hh).continuous.measurable
  have hpos : ∀ p, 0 < h p := fun p => (half_pos (P_pos _ _)).trans_le (hp p)
  have hi := hN.hasPotential hs.1 hm q
  have fi := hasPotential_mixed hs hh hN le_rfl ![d] q
  have hq := quotient_integrable hs.1 (Bernstein.wCount_le ![d]) hm fm hp
    (hN le_rfl ![d]) q
  have hf := form_cs hm fm hi fi hpos hq ξ e he
  have hb := form_background hs.1 hm hN (fun p => (hpos p).le) q ξ e he
  rw [matrixMixed_cut hs hh hN hχ, form_smul, form_add, form_smul, form_smul, abs_mul,
    cutMatrix, form_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_assoc |χ q|]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg (χ q))
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hc).trans hf)
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq (by ring)

end Coefficient
end Landau
