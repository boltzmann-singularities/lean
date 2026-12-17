module

public import Landau.Diffusion.Smooth
public import Landau.Construction.Cutoff

/-!
# A weighted Cauchy–Schwarz estimate for the diffusion

For the one-derivative term (`eq:CS`) we estimate the matrix for a
signed input f against the nonnegative quadratic form of the background h.
Testing a quadratic polynomial before integration handles the null space
of the kernel and of the cut-off matrix without dividing by an eigenvalue.
The cases k = 0 and k = 1 use the two summands of (`eq:kernel`) separately.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Landau

/-- Integration preserves a nonnegative quadratic form in two scalar variables. -/
theorem integral_sq_le_product {a b c : Vel → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hna : 0 ≤ a) (hnc : 0 ≤ c) (h : ∀ u, b u ^ 2 ≤ a u * c u) :
    (∫ u, b u) ^ 2 ≤ (∫ u, a u) * ∫ u, c u := by
  have hp (t : ℝ) : 0 ≤ (∫ u, a u) * (t * t) + (2 * (∫ u, b u)) * t + ∫ u, c u := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (ha.mul_const _) ((hb.const_mul _).mul_const _),
      ← integral_add (f := fun u => a u * (t * t) + 2 * b u * t)
        ((ha.mul_const (t * t)).add ((hb.const_mul 2).mul_const t)) hc]
    apply integral_nonneg
    intro u
    change 0 ≤ _
    have hs : 0 ≤ a u := hna u
    have hr : 0 ≤ c u := hnc u
    rcases hs.eq_or_lt with he | ht
    · have hbu := h u
      rw [← he, zero_mul] at hbu
      have hz : b u = 0 := sq_eq_zero_iff.mp (le_antisymm hbu (sq_nonneg _))
      simp only [← he, hz, zero_mul, mul_zero, zero_add]
      exact hr
    apply nonneg_of_mul_nonneg_right _ ht
    nlinarith only [sq_nonneg (a u * t + b u), h u]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

namespace Diffusion

/-- The weighted positive majorant for the signed input, for k equal to zero or one. -/
def partner (s : ℝ) (q : Phase) (k : ℕ) (u : Vel) : ℝ :=
  coulomb s q.1 q.2 u * (lam s (shift s q u).1 (shift s q u).2 ^ k) ^ 2

/-- Positivity of the majorant. -/
theorem partner_nonneg (s : ℝ) (q : Phase) (k : ℕ) : 0 ≤ partner s q k :=
  fun u => mul_nonneg (coulomb_nonneg _ _ _ u) (sq_nonneg _)

/-- Integrability of the one-derivative majorants. -/
theorem partner_integrable {s : ℝ} (hs : 0 < s) (q : Phase) {k : ℕ} (hk : k ≤ 1) :
    Integrable (partner s q k) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · unfold partner
    simpa using coulomb_integrable hs q.1 q.2
  · unfold partner
    simpa [shift] using coulomb_weight_integrable hs q.1 q.2

/-- Matching the powers of λ in (`eq:CS`). -/
theorem partner_estimate {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase)
    {k : ℕ} (hk : k ≤ 1) :
    (∫ u, partner s q k u) * lam s q.1 q.2 ^ 2 ≤
      kernelConstant * Lambda s * (lam s q.1 q.2 ^ k) ^ 2 := by
  have h := (kernel_quarter_le hs q.1 q.2).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le (Kernel.one_le_Lambda hs) (by norm_num)) kernelConstant_pos.le)
  have h₀ : 0 ≤ lam s q.1 q.2 ^ 2 * potential s q.1 q.2 :=
    mul_nonneg (sq_nonneg _) (potential_nonneg _ _ _)
  have h₁ : 0 ≤ ∫ u, partner s q 1 u := integral_nonneg (partner_nonneg _ _ _)
  simp only [partner, shift, pow_one] at h₁
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [partner, pow_zero, one_pow, mul_one, mul_comm _ (lam _ _ _ ^ 2)]
    exact (le_add_of_nonneg_right h₁).trans h
  · simp only [partner, shift, pow_one]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left h₀).trans h) (sq_nonneg _)

/-- The signed input is controlled relative to the background, pointwise. -/
theorem relative_sq {s L H F : ℝ} {p : Phase} {k : ℕ}
    (hH : P p.1 p.2 / 2 ≤ H) (hF : |F| ≤ L * weight k s p.1 p.2) :
    F ^ 2 ≤ H * (2 * L ^ 2 * P p.1 p.2 * (lam s p.1 p.2 ^ k) ^ 2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hF 2
  rw [sq_abs, weight] at h
  have hP := P_pos p.1 p.2
  refine h.trans ?_
  calc
    _ = P p.1 p.2 / 2 * (2 * L ^ 2 * P p.1 p.2 * (lam s p.1 p.2 ^ k) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

/-- Pointwise multiplication by the kernel retains the exact quadratic form
on the background side. -/
theorem pointwise_sq {s L H F : ℝ} {q : Phase} {k : ℕ} (u x : Vel) (j : Fin 3)
    (hH : P (shift s q u).1 (shift s q u).2 / 2 ≤ H)
    (hF : |F| ≤ L * weight k s (shift s q u).1 (shift s q u).2) :
    (form (K u) x (basisVec j) * F) ^ 2 ≤
      form (K u) x x * H * (2 * L ^ 2 * partner s q k u) := by
  have hh := (half_pos (P_pos _ _)).le.trans hH
  have he := form_K_le u (basisVec j)
  rw [norm_basisVec, one_pow, mul_one] at he
  have hx := form_K_nonneg u x
  have hc := (form_sq_le (K_posSemidef u) x (basisVec j)).trans
    (mul_le_mul_of_nonneg_left he hx)
  rw [mul_pow]
  refine (mul_le_mul hc (relative_sq (p := shift s q u) hH hF)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  simp only [partner, shift, coulomb]
  ring

end Diffusion

/-- General signed-input estimate. It needs only the upper estimate for f
and the lower estimate for h, together with absolute convergence. -/
theorem diffusion_cs {s L : ℝ} {h f : Phase → ℝ} {q : Phase} {k : ℕ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hk : k ≤ 1)
    (hm : Measurable h) (fm : Measurable f) (hi : HasPotential (h ∘ shift s q))
    (fi : HasPotential (f ∘ shift s q)) (hh : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p)
    (hf : ∀ p : Phase, |f p| ≤ L * weight k s p.1 p.2) (x : Vel) (j : Fin 3) :
    |form (diffusion s f q) x (basisVec j)| * lam s q.1 q.2 ≤
      Real.sqrt (2 * kernelConstant) * L * Real.sqrt (form (diffusion s h q) x x) *
        Real.sqrt (Lambda s) * lam s q.1 q.2 ^ k := by
  have ha := hm.comp (continuous_shift s q).measurable
  have hb := fm.comp (continuous_shift s q).measurable
  have hne : 0 ≤ h ∘ shift s q := fun _ => (half_pos (P_pos _ _)).le.trans (hh _)
  have hA := form_nonneg (average_posSemidef hi ha hne) x
  have hC := kernelConstant_pos
  have hΛ := zero_le_one.trans (Kernel.one_le_Lambda hs)
  have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
  have hsquare := integral_sq_le_product (hi.form_integrable ha x x)
    (fi.form_integrable hb x (basisVec j))
    ((Diffusion.partner_integrable hs.1 q hk).const_mul (2 * L ^ 2))
    (fun u => mul_nonneg (form_K_nonneg _ _) (hne u))
    (fun u => mul_nonneg (by positivity) (Diffusion.partner_nonneg _ _ _ u))
    (fun u => Diffusion.pointwise_sq (q := q) u x j (hh _) (hf _))
  rw [← form_average_of_entries (hi.entry ha), ← form_average_of_entries (fi.entry hb),
    integral_const_mul, ← diffusion_eq_average, ← diffusion_eq_average] at hsquare
  rw [← diffusion_eq_average] at hA
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)).trans ?_
  have hp := mul_le_mul_of_nonneg_left (Diffusion.partner_estimate hs q hk)
    (show 0 ≤ form (diffusion s h q) x x * (2 * L ^ 2) by positivity)
  simp only [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hΛ,
    Real.sq_sqrt (show 0 ≤ 2 * kernelConstant by positivity)]
  linarith only [hp]

end Landau
