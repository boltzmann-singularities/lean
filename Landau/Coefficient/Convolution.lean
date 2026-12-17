module

public import Landau.Coefficient.Parts
public import Landau.Coefficient.Near

/-!
# The differentiated convolution

Section 2, `eq:coeff`. On the far part we induct on the number of W
factors. Each integration by parts yields a derivative of the kernel
or a Z derivative of the input and costs at most twice the inverse
radius b. Combining this with the near estimate at b = 16 λ proves
`coefficient_integral_estimate` with constants uniform in the remaining time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real ContDiff

namespace Landau

namespace Coefficient

open Bernstein

/-- Without a W derivative no derivative of the kernel is needed. -/
theorem pure_velocity_bound {k n : ℕ} {s N b A : ℝ} {h : Phase → ℝ} {F : Vel → ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h)
    (q : Phase) (hn : n ≤ k) (I : Word n) (hI : wCount I = 0)
    (hA : 0 ≤ A) (hF : DerivativeControl 0 b A F) :
    |∫ u, F u * mixed I s h (shift s q u)| ≤ A * N * potential s q.1 q.2 := by
  have hi := hF.integrable hs hh hN hn I q
  rw [potential, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs
    ((coulomb_integrable hs.1 q.1 q.2).const_mul (A * N)) ?_)
  intro u
  have h' := hN hn I (shift s q u)
  simp only [shift, weight, hI, pow_zero, mul_one] at h'
  simp only [abs_mul, shift]
  exact (mul_le_mul (hF.abs_le u) h' (abs_nonneg _) (by positivity)).trans_eq
    (by rw [coulomb]; ring)

/-- The far part of the coefficient bound. The order of kernel control
is the number of remaining W factors, not the length of the word. -/
theorem far_bound {k n : ℕ} {s N b A : ℝ} {h : Phase → ℝ} {F : Vel → ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h)
    (q : Phase) (hb : 1 ≤ b) (m : ℕ) (hn : n ≤ k) (I : Word n) (hI : wCount I = m)
    (hA : 0 ≤ A) (hF : DerivativeControl m b A F) :
    |∫ u, F u * mixed I s h (shift s q u)| ≤ A * N * (2 * b) ^ m * potential s q.1 q.2 := by
  induction m generalizing n A F with
  | zero =>
    rw [pow_zero, mul_one]
    exact pure_velocity_bound hs hh hN q hn I hI hA hF
  | succ m ih =>
    have hb₀ := zero_lt_one.trans_le hb
    obtain ⟨l, i, J, hl, hw, he⟩ := extract_spatial I s hh (by omega)
    have h₁ : l + 1 ≤ k := by omega
    have h₂ : wCount J = m := by omega
    have h₃ : wCount (prepend (false, i) J) = m := by simp [cost, h₂]
    have hleft := ih (Nat.le_of_succ_le h₁) J h₂ (mul_nonneg hA hb₀.le) (hF.step i)
    have hright := ih h₁ (prepend (false, i) J) h₃ hA hF.lower
    rw [he, ← mixed_cons (true, i) J s hh, parts_step hF hs hh hN h₁ J q i]
    refine (abs_sub _ _).trans ((add_le_add hleft hright).trans ?_)
    have hN' := hN.nonneg
    have hp := potential_nonneg s q.1 q.2
    have hmul : 0 ≤ A * N * (2 * b) ^ m * potential s q.1 q.2 := by positivity
    rw [pow_succ]
    linarith [le_mul_of_one_le_right hmul hb]

/-- Combine the two kernels after differentiating, with the splitting
radius frozen at the point of evaluation. -/
theorem split_bound {k n : ℕ} {s N A : ℝ} {h : Phase → ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound k s N h)
    (hn : n ≤ k) (I : Word n) (q : Phase) (i j : Fin 3) (hA : 0 ≤ A)
    (hF : DerivativeControl k (radiusInv s q) A (far (radiusInv s q) i j)) :
    |∫ u, K u i j * mixed I s h (shift s q u)| ≤
      ((1 + A) * 32 ^ k) * N * lam s q.1 q.2 ^ wCount I * potential s q.1 q.2 := by
  let b := radiusInv s q
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 16).trans (radiusInv_lower hs.1.le q)
  have hN' := hN.nonneg
  have hℓ := zero_lt_one.trans_le (one_le_lam hs.1.le q.1 q.2)
  have hp := potential_nonneg s q.1 q.2
  have hw := (wCount_le I).trans hn
  have hctrl : DerivativeControl (wCount I) b A (far b i j) :=
    ⟨hF.smooth, fun _ hc => hF.estimate (hc.trans hw)⟩
  obtain ⟨hi, hnear⟩ := near_bound hs.1 hN' hh hN hn I q i j
  have hj := hF.integrable hs hh hN hn I q
  have hfar := far_bound hs hh hN q hb (wCount I) hn I rfl hA hctrl
  have he : (fun u => K u i j * mixed I s h (shift s q u)) =
      fun u => near b i j u * mixed I s h (shift s q u) +
        far b i j u * mixed I s h (shift s q u) := by
    funext u
    rw [far_eq (zero_lt_one.trans_le hb), near]
    ring
  rw [he, integral_add hi hj]
  refine (abs_add_le _ _).trans ((add_le_add hnear hfar).trans ?_)
  have hb' : 2 * b = 32 * lam s q.1 q.2 := by unfold b radiusInv; ring
  rw [hb', mul_pow]
  have hc := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) hw
  have hpos : 0 ≤ (1 + A) * N * lam s q.1 q.2 ^ wCount I * potential s q.1 q.2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hc hpos]

end Coefficient

/-- A uniform estimate for the differentiated integral in `eq:coeff`.
Only the derivatives up to the requested order enter the majorant. -/
theorem coefficient_integral_estimate (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℝ), s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |∫ u, K u i j * mixed I s h (shift s q u)| ≤
        C * N * lam s q.1 q.2 ^ wCount I * potential s q.1 q.2 := by
  obtain ⟨A, hA, hF⟩ := Coefficient.far_control k
  refine ⟨(1 + A) * 32 ^ k, one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by norm_num)), ?_⟩
  intro s hs h hh N hN n hn I q i j
  have hb : 0 < Coefficient.radiusInv s q :=
    (by norm_num : (0 : ℝ) < 16).trans_le (Coefficient.radiusInv_lower hs.1.le q)
  exact Coefficient.split_bound hs hh hN hn I q i j (zero_le_one.trans hA) (hF _ hb i j)

end Landau
