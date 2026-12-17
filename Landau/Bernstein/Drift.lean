module

public import Landau.Bernstein.Operator
public import Landau.Bernstein.Dissipation

/-!
# Commuting the principal diffusion through the weight

For the part of (3.4) in which the coefficient is untouched, the product rule
gives the principal diffusion on the normalised component, a drift term and
a zeroth-order term. We use positivity of the diffusion to control the drift
by a single square root of the dissipation. No inverse diffusion appears.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace Landau.Bernstein

variable {k n : ℕ} {s C a : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat}

/-- Linearity of a frozen diffusion. -/
theorem diffuse_add (s : ℝ) (B : Mat) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (q : Phase) :
    diffuse s B (fun p => g p + h p) q = diffuse s B g q + diffuse s B h q := by
  have hd (v w : Phase) : fderiv ℝ (fderiv ℝ (fun p => g p + h p)) q v w =
      fderiv ℝ (fderiv ℝ g) q v w + fderiv ℝ (fderiv ℝ h) q v w := by
    rw [← directional_twice v w (hg.add hh), funext (directional_add w hg hh),
      directional_add v (directional_smooth w hg) (directional_smooth w hh),
      directional_twice v w hg, directional_twice v w hh]
  simp only [diffuse, hd, mul_add, Finset.sum_add_distrib]

/-- Split the incoming profile off the perturbation under an arbitrary matrix.
In particular one may take a differentiated matrix here. -/
theorem diffuse_mixed_split (I : Word n) (s : ℝ) (B : Mat) (hg : ContDiff ℝ ∞ g) (q : Phase) :
    diffuse s B (mixed I s g) q =
      diffuse s B (mixed I s initial) q + diffuse s B (mixed I s (g - initial)) q := by
  have he : mixed I s g = fun p => mixed I s initial p + mixed I s (g - initial) p := by
    funext p
    have hp : mixed I s (g - initial) p = mixed I s g p - mixed I s initial p :=
      mixed_sub I s hg initial_smooth p
    rw [hp, add_sub_cancel]
  rw [he]
  exact diffuse_add s B (mixed_smooth I s initial_smooth)
    (mixed_smooth I s (hg.sub initial_smooth)) q

/-- The two terms arising when the diffusion hits the weight at least once. -/
def weightError (I : Word n) (s : ℝ) (B : Mat) (f : Phase → ℝ) (q : Phase) : ℝ :=
  component I s f q * diffuse s B (pWeight (wCount I) s) q +
    2 * form B (yGrad s (pWeight (wCount I) s) q) (yGrad s (component I s f) q)

/-- The scalar envelope for the current perturbation in (3.4). -/
def localEnvelope (k : ℕ) (s a : ℝ) (A : Phase → Mat) (g : Phase → ℝ) (q : Phase) : ℝ :=
  envelope (Lambda s) a (dissipation k s (A q) (g - initial) q)

/-- The scalar envelope includes the pure logarithmic term. -/
theorem log_growth_le_local (q : Phase) : Lambda s * (1 + a) ≤ localEnvelope k s a A g q :=
  le_add_of_nonneg_right (by positivity)

namespace Slice

variable (H : Slice k s C a g h χ A)
include H

/-- The current perturbation is spatially smooth. -/
theorem perturb_smooth : ContDiff ℝ ∞ (g - initial) := H.current.sub initial_smooth

/-- The scalar envelope includes the product with the height. -/
theorem height_le (q : Phase) : Lambda s * a ≤ localEnvelope k s a A g q :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) H.log_pos.le).trans (log_growth_le_local q)

/-- The scalar envelope is nonnegative. -/
theorem local_nonneg (q : Phase) : 0 ≤ localEnvelope k s a A g q :=
  (mul_nonneg H.log_pos.le H.height).trans (H.height_le q)

/-- The scalar envelope dominates the sharp rate times the allowed growth. -/
theorem rate_growth_le (q : Phase) : (1 + a) * Rate s q.2 ≤ localEnvelope k s a A g q := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (rate_le_lambda H.time _)
    (add_nonneg zero_le_one H.height)).trans (log_growth_le_local q)

/-- The rate alone is also admissible. -/
theorem rate_le (q : Phase) : Rate s q.2 ≤ localEnvelope k s a A g q :=
  (le_mul_of_one_le_left (H.rate_pos q).le
    (le_add_of_nonneg_right H.height)).trans (H.rate_growth_le q)

/-- This second term in the envelope is paired with one gradient in the
Cauchy–Schwarz estimates. -/
theorem gradient_le (q : Phase) :
    Real.sqrt (Lambda s) * Real.sqrt (dissipation k s (A q) (g - initial) q) ≤
      localEnvelope k s a A g q :=
  le_add_of_nonneg_left (mul_nonneg H.log_pos.le (add_nonneg zero_le_one H.height))

/-- A bound for the part with both Y derivatives on the weight. -/
theorem diffuse_weight_le {j : ℕ} (hj : j ≤ k) (q : Phase) :
    |diffuse s (A q) (pWeight j s) q| ≤ 9 * C ^ 2 * pWeight j s q * Lambda s := by
  have hp := pWeight_pos j H.time.1.le q
  have hc := H.pos
  refine (diffuse_le (F := C * pWeight j s q) (by positivity) (H.entry q) ?_).trans_eq (by ring)
  intro i l
  exact (H.weights j hj q i l).2.trans_eq (by ring)

/-- The diffusion quadratic form of the weight gradient. -/
theorem form_weight_le {j : ℕ} (hj : j ≤ k) (q : Phase) :
    form (A q) (yGrad s (pWeight j s) q) (yGrad s (pWeight j s) q) ≤
      9 * C ^ 3 * pWeight j s q ^ 2 * Lambda s := by
  refine (le_abs_self _).trans ?_
  rw [show 9 * C ^ 3 * pWeight j s q ^ 2 * Lambda s =
    9 * (C * Lambda s * (C * pWeight j s q) ^ 2) by ring]
  refine abs_sum_matrix fun i l => ?_
  have hw (i : Fin 3) := (H.weights j hj q i i).1
  have hc := H.pos
  have hp := pWeight_pos j H.time.1.le q
  have hl := H.lam_pos q
  rw [mul_assoc, abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (hw i) (hw l) (abs_nonneg _) (by positivity)) (abs_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_right (H.entry q i l) (sq_nonneg (C * pWeight j s q)) using 1
  ring

/-- One square root of Λ and no power of the local derivative multiplier. -/
theorem sqrt_form_weight_le {j : ℕ} (hj : j ≤ k) (q : Phase) :
    Real.sqrt (form (A q) (yGrad s (pWeight j s) q) (yGrad s (pWeight j s) q)) ≤
      3 * C ^ 2 * pWeight j s q * Real.sqrt (Lambda s) := by
  have hp := pWeight_pos j H.time.1.le q
  have hl := H.log_pos
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (H.form_weight_le hj q).trans ?_⟩
  rw [mul_pow, Real.sq_sqrt hl.le]
  refine mul_le_mul_of_nonneg_right ?_ hl.le
  rw [show (3 * C ^ 2 * pWeight j s q) ^ 2 = 9 * C ^ 4 * pWeight j s q ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.one (by decide : 3 ≤ 4)) (by norm_num))
    (sq_nonneg _)

/-- The only price for the drift is a gradient controlled by the dissipation. -/
theorem drift_le (hn : n ≤ k) (I : Word n) (q : Phase) :
    |form (A q) (yGrad s (pWeight (wCount I) s) q) (yGrad s (component I s (g - initial)) q)| ≤
      3 * C ^ 2 * pWeight (wCount I) s q * localEnvelope k s a A g q := by
  have hp := pWeight_pos (wCount I) H.time.1.le q
  have hj := (wCount_le I).trans hn
  refine (abs_form_le (H.psd q) _ _).trans ?_
  refine (mul_le_mul (H.sqrt_form_weight_le hj q)
    (Real.sqrt_le_sqrt (form_component_le_dissipation hn I (H.psd q) s (g - initial) q))
    (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.gradient_le q) (by positivity)

/-- The combined error from normalising one derivative of the perturbation. -/
theorem weightError_le (hn : n ≤ k) (I : Word n) (q : Phase)
    (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |weightError I s (A q) (g - initial) q| ≤
      15 * C ^ 2 * pWeight (wCount I) s q * localEnvelope k s a A g q := by
  have hp := pWeight_pos (wCount I) H.time.1.le q
  have hj := (wCount_le I).trans hn
  unfold weightError
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hv := mul_le_mul (abs_component_le hn I H.height hq)
    (H.diffuse_weight_le hj q) (abs_nonneg _) H.height
  have hg := mul_le_mul_of_nonneg_left (H.drift_le hn I q) (by norm_num : (0 : ℝ) ≤ 2)
  have hle := mul_le_mul_of_nonneg_left (H.height_le q)
    (by positivity : 0 ≤ 9 * C ^ 2 * pWeight (wCount I) s q)
  linarith only [hv, hg, hle]

/-- Exact principal part of the commuted equation, including the terms
arising from the incoming profile and the weight. -/
theorem diffuse_mixed_eq (I : Word n) (q : Phase) :
    diffuse s (A q) (mixed I s g) q =
      diffuse s (A q) (mixed I s initial) q +
      pWeight (wCount I) s q * diffuse s (A q) (component I s (g - initial)) q +
      weightError I s (A q) (g - initial) q := by
  rw [diffuse_mixed_split I s (A q) H.current, mixed_eq_weight_mul I H.time.1.le (g - initial),
    diffuse_mul (H.psd q) s ((pWeight_smooth _ _).of_le (by simp))
      ((component_smooth I H.time.1.le H.perturb_smooth).of_le (by simp)), weightError]
  ring

end Slice
end Landau.Bernstein
