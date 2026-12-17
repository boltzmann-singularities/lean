module

public import Landau.Diffusion.Quadratic
public import Landau.Coefficient.Finite

/-!
# The quotient integral in the first Cauchy–Schwarz estimate

For the first line of `eq:CS` we retain the actual quotient (dh)²/h.
The kernel inequality is applied with an arbitrary unit right vector.
Integrability uses just the lower bound P/2 and the growth estimate on
the signed input, with zero or one power of the partner weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace Landau.Coefficient

/-- The scalar integrand for the signed input f against a background h. -/
def quotient (s : ℝ) (q : Phase) (h f : Phase → ℝ) (u : Vel) : ℝ :=
  ‖u‖⁻¹ * f (shift s q u) ^ 2 / h (shift s q u)

variable {s N : ℝ} {h f : Phase → ℝ} {q : Phase} {k : ℕ}

/-- The quotient is nonnegative. -/
theorem quotient_nonneg (hp : ∀ p, 0 < h p) (s : ℝ) (q : Phase) (f : Phase → ℝ) :
    0 ≤ quotient s q h f := fun u =>
  div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hp _).le

/-- Domination by the same partner integrand as in the scalar kernel estimate. -/
theorem quotient_le (hp : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p)
    (hf : ∀ p : Phase, |f p| ≤ N * weight k s p.1 p.2) (q : Phase) (u : Vel) :
    quotient s q h f u ≤ 2 * N ^ 2 * Diffusion.partner s q k u := by
  have hh := (half_pos (P_pos _ _)).trans_le (hp (shift s q u))
  have hs := Diffusion.relative_sq (p := shift s q u) (hp _) (hf _)
  refine (div_le_iff₀ hh).mpr ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ‖u‖⁻¹)).trans_eq ?_)
  simp only [Diffusion.partner, shift, coulomb]
  ring

/-- Absolute convergence for the first-line integral in `eq:CS`. -/
theorem quotient_integrable (hs : 0 < s) (hk : k ≤ 1)
    (hm : Measurable h) (fm : Measurable f)
    (hp : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p)
    (hf : ∀ p : Phase, |f p| ≤ N * weight k s p.1 p.2) (q : Phase) :
    Integrable (quotient s q h f) := by
  have hh : ∀ p, 0 < h p := fun p => (half_pos (P_pos _ _)).trans_le (hp p)
  have hc := (continuous_shift s q).measurable
  refine ((Diffusion.partner_integrable hs q hk).const_mul (2 * N ^ 2)).mono' ?_ ?_
  · exact ((measurable_norm.inv.mul ((fm.comp hc).pow_const 2)).div
      (hm.comp hc)).aestronglyMeasurable
  · refine .of_forall fun u => ?_
    rw [Real.norm_of_nonneg (quotient_nonneg hh s q f u)]
    exact quotient_le hp hf q u

/-- Scalar estimate for the square root of the quotient integral. -/
theorem sqrt_quotient_le (hs : s ∈ Ioc (0 : ℝ) 1) (hN : 0 ≤ N) (hk : k ≤ 1)
    (hm : Measurable h) (fm : Measurable f)
    (hp : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p)
    (hf : ∀ p : Phase, |f p| ≤ N * weight k s p.1 p.2) (q : Phase) :
    √(∫ u, quotient s q h f u) * lam s q.1 q.2 ≤
      √(2 * kernelConstant) * N * √(Lambda s) * lam s q.1 q.2 ^ k := by
  have hh : ∀ p, 0 < h p := fun p => (half_pos (P_pos _ _)).trans_le (hp p)
  have hn := integral_nonneg (μ := volume) (quotient_nonneg hh s q f)
  have hΛ := zero_le_one.trans (Kernel.one_le_Lambda hs)
  have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
  have hc := kernelConstant_pos
  have hi := integral_mono (quotient_integrable hs.1 hk hm fm hp hf q)
    ((Diffusion.partner_integrable hs.1 q hk).const_mul (2 * N ^ 2)) (quotient_le hp hf q)
  rw [integral_const_mul] at hi
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hΛ,
    Real.sq_sqrt (show 0 ≤ 2 * kernelConstant by positivity)]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans
    ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left (Diffusion.partner_estimate hs q hk)
      (by positivity : 0 ≤ 2 * N ^ 2)).trans_eq (by ring)))

private theorem pointwise_cs (u ξ e : Vel) (he : ‖e‖ = 1) {H : ℝ} (hH : 0 < H) (F : ℝ) :
    (form (K u) ξ e * F) ^ 2 ≤ form (K u) ξ ξ * H * (‖u‖⁻¹ * F ^ 2 / H) := by
  have ha := form_K_le u e
  rw [he, one_pow, mul_one] at ha
  have hb := (form_sq_le (K_posSemidef u) ξ e).trans
    (mul_le_mul_of_nonneg_left ha (form_K_nonneg _ _))
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg F)).trans_eq (by field_simp)

/-- The uncut Cauchy–Schwarz inequality with any unit vector on the
right. No estimate on a least eigenvalue is needed. -/
theorem form_cs (hm : Measurable h) (fm : Measurable f)
    (hi : HasPotential (h ∘ shift s q)) (fi : HasPotential (f ∘ shift s q))
    (hp : ∀ p, 0 < h p) (hq : Integrable (quotient s q h f)) (ξ e : Vel) (he : ‖e‖ = 1) :
    |form (diffusion s f q) ξ e| ≤
      √(form (diffusion s h q) ξ ξ) * √(∫ u, quotient s q h f u) := by
  have ha := hm.comp (continuous_shift s q).measurable
  have hb := fm.comp (continuous_shift s q).measurable
  have hn : 0 ≤ h ∘ shift s q := fun u => (hp _).le
  have hA := form_nonneg (average_posSemidef hi ha hn) ξ
  have hB := integral_nonneg (μ := volume) (quotient_nonneg hp s q f)
  have hsquare := integral_sq_le_product (hi.form_integrable ha ξ ξ)
    (fi.form_integrable hb ξ e) hq
    (fun u => mul_nonneg (form_K_nonneg _ _) (hn u))
    (quotient_nonneg hp s q f)
    (fun u => pointwise_cs u ξ e he (hp _) (f (shift s q u)))
  rw [← form_average_of_entries (hi.entry ha), ← form_average_of_entries (fi.entry hb)] at hsquare
  rw [diffusion_eq_average, diffusion_eq_average]
  apply le_of_sq_le_sq _ (by positivity)
  rwa [sq_abs, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

end Landau.Coefficient
