module

public import Landau.Diffusion.Positivity
public import Landau.Data.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Domination on pre-focusing slabs

For differentiation of the coefficients in §2 and the limit in §3,
we give a common integrable bound for every fixed number of derivatives.
On a bounded set of points q and with s bounded below, the incoming
cost λ is itself bounded. Indeed either the incoming position has
length at least s, or the incoming velocity is bounded. This allows the
simpler majorant `coulombTail` with no extra powers of velocity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace Landau

/-- Common majorant at positive distance δ from the final time. -/
def coulombTail (δ : ℝ) (u : Vel) : ℝ := ‖u‖⁻¹ * Real.exp (-δ * ‖u‖)

/-- The singularity at zero and the exponential decay at infinity are both
integrable, even with an extra power of the relative speed. -/
theorem integrable_coulombTail_mul_pow {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Integrable (fun u : Vel => coulombTail δ u * ‖u‖ ^ m) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (neg_one_lt_zero.trans_le (by positivity) : -(1 : ℝ) < ((m + 1 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) < 1) hδ
  simp only [Real.rpow_natCast, Real.rpow_one] at hi
  unfold coulombTail
  rw [integrable_fun_norm_addHaar volume (f := fun r => r⁻¹ * Real.exp (-δ * r) * r ^ m),
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr hi
  intro r hr
  have hr' : 0 < r := hr
  simp only [smul_eq_mul, show 3 - 1 = (2 : ℕ) by rfl, pow_succ]
  field_simp

/-- The Coulomb majorant without polynomial losses. -/
theorem integrable_coulombTail {δ : ℝ} (hδ : 0 < δ) : Integrable (coulombTail δ) := by
  simpa using integrable_coulombTail_mul_pow hδ 0

/-- Exponential decay after the translation, with the spatial base point in a ball. -/
theorem P_shift_le_exp {s δ R : ℝ} {q : Phase} (hs : 0 < s) (hδ : δ ≤ s)
    (hq : ‖q‖ ≤ R) (u : Vel) :
    P (shift s q u).1 (shift s q u).2 ≤ Real.exp (1 + R) * Real.exp (-δ * ‖u‖) := by
  have h₁ := (norm_fst_le q).trans hq
  have h₂ := norm_sub_norm_le (s • u) q.1
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hs.le] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hδ (norm_nonneg u)
  have ha : B (bracket (q.2 - u)) * Phi (D (bracket (q.2 - u)) • (q.1 - s • u)) ≤ 1 :=
    (mul_le_of_le_one_left (Phi_pos _).le (B_le_one (one_le_bracket _))).trans (Phi_le_one _)
  rw [← Real.exp_add]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le ha).trans
    (Real.exp_le_exp.mpr (by
      change 1 - bracket (q.1 - s • u) ≤ _
      linarith only [h₁, h₂, h₃, norm_le_bracket (q.1 - s • u)]))

/-- A uniform bound for the translated weight on a ball of radius R. -/
def incomingCost (δ R : ℝ) : ℝ := max 2 (1 + D (1 + R + (1 + R) / δ))

/-- For s bounded below, either the y-localisation controls λ or u stays bounded. -/
theorem lam_shift_le {s δ R : ℝ} {q : Phase} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hδ : 0 < δ) (hδs : δ ≤ s) (hq : ‖q‖ ≤ R) (u : Vel) :
    lam s (shift s q u).1 (shift s q u).2 ≤ incomingCost δ R := by
  rcases le_or_gt s ‖q.1 - s • u‖ with h | h
  · exact (lam_le_two_of_le_norm h _).trans (le_max_left _ _)
  have hh := norm_sub_norm_le (s • u) q.1
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hs.1.le] at hh
  have hu : ‖u‖ ≤ (1 + R) / δ := by
    rw [le_div_iff₀ hδ]
    linarith only [hh, (norm_fst_le q).trans hq, h, hs.2,
      mul_le_mul_of_nonneg_right hδs (norm_nonneg u)]
  have hR : bracket (q.2 - u) ≤ 1 + R + (1 + R) / δ := by
    linarith only [bracket_le_one_add_norm (q.2 - u), norm_sub_le q.2 u, hu, (norm_snd_le q).trans hq]
  have hr := (bracket_pos (q.2 - u)).le
  have hz := (zeta_le_D (q.1 - s • u) (q.2 - u)).trans (D_strictMonoOn.monotoneOn hr (hr.trans hR) hR)
  exact (add_le_add_right ((mul_le_of_le_one_left (zeta_pos _ _).le hs.2).trans hz) 1).trans
    (le_max_right _ _)

/-- A common coefficient for all the scalar bounds at a given order. -/
def localFactor (δ R N : ℝ) (n : ℕ) : ℝ :=
  N * Real.exp (1 + R) * incomingCost δ R ^ n

/-- Any fixed mixed derivative inherits the exponential in the incoming profile. -/
theorem NormBound.mixed_shift_le {k n : ℕ} {s δ R N : ℝ} {h : Phase → ℝ}
    (hh : NormBound k s N h) (hs : s ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hn : n ≤ k) (I : Word n) {q : Phase} (hq : ‖q‖ ≤ R) (u : Vel) :
    |mixed I s h (shift s q u)| ≤ localFactor δ R N n * Real.exp (-δ * ‖u‖) := by
  have hi := one_le_lam hs.1.le (shift s q u).1 (shift s q u).2
  have hl := (pow_le_pow_right₀ hi (Bernstein.wCount_le I)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hi) (lam_shift_le hs hδ hδs hq u) n)
  refine (hh hn I _).trans ?_
  rw [weight, ← mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (P_shift_le_exp hs.1 hδs hq u) hh.nonneg)
    hl (pow_nonneg (zero_le_one.trans hi) _) (mul_nonneg hh.nonneg (by positivity))).trans_eq
      (by unfold localFactor; ring)

/-- Pass from the scaled coordinates to the full operator norm of each derivative. -/
theorem NormBound.iteratedFDeriv_shift_le {k n : ℕ} {s δ R N : ℝ} {h : Phase → ℝ}
    (hh : NormBound k s N h) (hs : s ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hn : n ≤ k) {q : Phase} (hq : ‖q‖ ≤ R) (u : Vel) :
    ‖iteratedFDeriv ℝ n h (shift s q u)‖ ≤
      (6 ^ n * (δ⁻¹ ^ n * localFactor δ R N n)) * Real.exp (-δ * ‖u‖) := by
  rw [mul_assoc, mul_assoc]
  apply norm_iteratedFDeriv_le_of_mixed
  intro I
  have hI := Bernstein.mixed_scale I s⁻¹ s h (shift s q u)
  rw [inv_mul_cancel₀ hs.1.ne'] at hI
  rw [hI, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.1.le) _)]
  have he := (pow_le_pow_left₀ (inv_nonneg.mpr hs.1.le) (inv_anti₀ hδ hδs) (wCount I)).trans
    (pow_le_pow_right₀ (one_le_inv₀ hδ |>.mpr (hδs.trans hs.2)) (Bernstein.wCount_le I))
  exact mul_le_mul he (hh.mixed_shift_le hs hδ hδs hn I hq u) (abs_nonneg _) (by positivity)

/-- The scalar potential of every controlled derivative exists absolutely. -/
theorem hasPotential_mixed {s N : ℝ} {h : Phase → ℝ} {k n : ℕ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h) (hn : n ≤ k) (I : Word n) (q : Phase) :
    HasPotential (mixed I s h ∘ shift s q) := by
  have hm := (Bernstein.mixed_smooth I s hh).continuous.comp (continuous_shift s q)
  refine ((integrable_coulombTail hs.1).const_mul (localFactor s ‖q‖ N n)).mono'
    (measurable_norm.inv.mul hm.measurable).aestronglyMeasurable (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹)]
  exact (mul_le_mul_of_nonneg_left (hN.mixed_shift_le hs hs.1 le_rfl hn I le_rfl u)
    (by positivity : 0 ≤ ‖u‖⁻¹)).trans_eq (mul_left_comm _ _ _)

end Landau
