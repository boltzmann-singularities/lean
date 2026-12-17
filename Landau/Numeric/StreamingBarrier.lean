module

public import Landau.Numeric.StreamingEquation

/-!
# Comparison for the unscaled first derivatives

We compare F² with b(t) P, where b rises from r²/16 to at most
r²/4. When sD ≥ 1 the scaled estimate already rules out contact.
Elsewhere the equation and the square-root potential give a strict
inequality for the time derivative. Each comparison halves the
constant in the estimate |F| ≤ r √P.
-/

@[expose] public section
noncomputable section

open Real Set Filter
open scoped ContDiff
namespace Landau.Numeric.Streaming
open Bernstein

variable {s r t ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
  {F : Phase → ℝ} {q : Phase} {b : ℝ}

/-- A useful local normalisation of the incoming derivative. -/
theorem profile_derivative_le_root (q : Phase) :
    P q.1 q.2 * D (bracket q.2) ≤ √(P q.1 q.2) := by
  calc
    _ = √(P q.1 q.2) * (√(P q.1 q.2) * D (bracket q.2)) := by
      rw [← mul_assoc, Real.mul_self_sqrt (P_pos _ _).le]
    _ ≤ _ := mul_le_of_le_one_right (sqrt_nonneg _) (root_mul_D_le_one _ _)

/-- Outside the region where unscaled derivatives might be large,
the numerical second-order estimate suffices directly. -/
theorem far_le (hs : 0 < s) (hn : NormBound 2 s (10 ^ 13) F)
    (I : Word 1) (hq : 1 ≤ s * D (bracket q.2)) :
    |mixed I 1 F q| ≤ 2 * 10 ^ 13 * √(P q.1 q.2) := by
  have hl : lam s q.1 q.2 ≤ 2 * (s * D (bracket q.2)) := by
    unfold lam
    linarith only [hq, mul_le_mul_of_nonneg_left (zeta_le_D q.1 q.2) hs.le]
  have hp := P_pos q.1 q.2
  have hd := one_le_D (one_le_bracket q.2)
  have h₁ : lam s q.1 q.2 ^ wCount I ≤ s ^ wCount I * (2 * D (bracket q.2)) := by
    have := wCount_le I
    rcases show wCount I = 0 ∨ wCount I = 1 by omega with h | h
    · rw [h, pow_zero, pow_zero, one_mul]
      linarith
    · rw [h, pow_one, pow_one]
      exact hl.trans_eq (mul_left_comm _ _ _)
  have h := hn (by decide : 1 ≤ 2) I q
  rw [mixed_eq_pow, abs_mul, abs_of_pos (pow_pos hs _), weight] at h
  refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hs _)
  calc
    _ ≤ 10 ^ 13 * (P q.1 q.2 * (s ^ wCount I * (2 * D (bracket q.2)))) := by gcongr
    _ = s ^ wCount I * (2 * 10 ^ 13 * (P q.1 q.2 * D (bracket q.2))) := by ring
    _ ≤ _ := by gcongr; exact profile_derivative_le_root q

/-- The scalar barrier coefficient. -/
def height (r t : ℝ) : ℝ := r ^ 2 / 16 * (1 + rateTime t)

/-- The primitive of the integrable potential cost is bounded by three. -/
theorem height_bounds (r : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    height r t ∈ Icc (r ^ 2 / 16) (r ^ 2 / 4) := by
  have h : 0 ≤ rateTime t := by
    have hs : √(1 - t) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith [ht.1])
    unfold rateTime
    linarith [ht.1]
  unfold height
  constructor
  · linarith only [mul_nonneg (sq_nonneg r) h]
  · linarith only [mul_le_mul_of_nonneg_left (rateTime_le ht.2.le) (sq_nonneg r)]

/-- The speed of the comparison function. -/
theorem height_deriv (r : ℝ) (ht : t < 1) :
    HasDerivAt (height r) (r ^ 2 / 16 * (1 + (1 - t) ^ (-(1 / 2 : ℝ)))) t :=
  ((rateTime_deriv ht).const_add 1).const_mul _

private theorem peak_algebra {p w X G A B H : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hw : 1 ≤ w) (hb : b ∈ Icc 0 (r ^ 2))
    (hX : |X| ≤ r) (hG : |G| ≤ 2 * p)
    (hd : 2 * X * A ≤ b * B)
    (hB : |B| ≤ 10 ^ 18 * 2 * (p * w))
    (hH : |H| ≤ 10 ^ 18 * r * (p * w))
    (he : 0 < ε) (hε : ε ≤ ((10 : ℝ) ^ 301)⁻¹) :
    2 * X * (ε * (A + H + 16 * π * G * X)) < r ^ 2 / 16 * w * p := by
  have hw' := zero_lt_one.trans_le hw
  have hA := hd.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hB) hb.1)
  have hA' := hA.trans (mul_le_mul_of_nonneg_right hb.2 (by positivity))
  have hH' : X * H ≤ r * (10 ^ 18 * r * (p * w)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hX hH (abs_nonneg _) hr.le
  have hG' : π * G * X ^ 2 ≤ 4 * (2 * (p * w)) * r ^ 2 := by
    have hg := ((le_abs_self _).trans hG).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le hw) (by norm_num))
    have hπ := (mul_le_mul_of_nonneg_left hg pi_pos.le).trans
      (mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity))
    exact (mul_le_mul_of_nonneg_right hπ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hX.trans (le_abs_self _))) (by positivity))
  have hs : (10 : ℝ) ^ 20 * ε < 1 / 16 := by
    have h := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 21 ≤ 300)) he.le).trans
      (cap hε)
    linarith only [h]
  have hu : 2 * X * (A + H + 16 * π * G * X) ≤ 10 ^ 20 * (r ^ 2 * (p * w)) := by
    linarith only [hA', hH', hG', show 0 < r ^ 2 * p * w by positivity]
  calc
    _ = ε * (2 * X * (A + H + 16 * π * G * X)) := by ring
    _ ≤ ε * (10 ^ 20 * (r ^ 2 * (p * w))) := mul_le_mul_of_nonneg_left hu he.le
    _ = 10 ^ 20 * ε * (r ^ 2 * (p * w)) := by ring
    _ < 1 / 16 * (r ^ 2 * (p * w)) := mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by ring

/-- Strict upper bound on the derivative of F² at a contact in the
region sD ≤ 1. The coefficient derivative is the potential of F. -/
theorem peak (hg : Controlled ε C g) (hn : Estimates ε g)
    (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹) (hr : 0 < r)
    (I : Word 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hF : ∀ p : Phase, |mixed I 1 (g t) p| ≤ r * √(P p.1 p.2))
    (hq : (1 - t) * D (bracket q.2) ≤ 1)
    (hm : ∀ p, mixed I 1 (g t) p ^ 2 - height r t * initial p ≤
      mixed I 1 (g t) q ^ 2 - height r t * initial q) :
    2 * mixed I 1 (g t) q * mixed I 1 (movingRhs ε (1 - t) (g t)) q <
      r ^ 2 / 16 * (1 + (1 - t) ^ (-(1 / 2 : ℝ))) * initial q := by
  have hs := sub_pos.mpr ht.2
  have hu := hg.smooth _ ht
  have hb := height_bounds r ht
  have hb' : height r t ∈ Icc 0 (r ^ 2) :=
    ⟨(by positivity : 0 ≤ r ^ 2 / 16).trans hb.1,
      hb.2.trans (div_le_self (sq_nonneg _) (by norm_num))⟩
  have hp (p : Phase) : P p.1 p.2 ≤ 1 := (P_le_B _ _).trans (B_le_one (one_le_bracket _))
  have hG (p : Phase) : |g t p| ≤ 2 * P p.1 p.2 := by
    rw [abs_of_nonneg ((half_pos (P_pos _ _)).le.trans (hn.range _ ht p).1)]
    exact (hn.range _ ht p).2
  have hG' (p : Phase) : |g t p| ≤ 2 * √(P p.1 p.2) := by
    apply (hG p).trans
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (by rw [sq]; exact mul_le_of_le_one_right (P_pos _ _).le (hp p))) (by norm_num)
  have hN : NormBound 2 (1 - t) (10 ^ 13) initial :=
    normBound_mono hs.le (by decide : 2 ≤ 4) (by norm_num : (10 : ℝ)^12 ≤ 10^13)
      (normBound_P_numeric hs.le (sub_le_self _ ht.1))
  have hA := diffusion_posSemidef hs hu.continuous.measurable (hn.norm _ ht)
    (fun p => (half_pos (P_pos _ _)).le.trans (hn.range _ ht p).1) q
  rw [first_rhs hg I ht]
  exact peak_algebra hr (P_pos q.1 q.2) (le_add_of_nonneg_right (by positivity)) hb'
    ((hF q).trans (mul_le_of_le_one_right hr.le
      ((Real.sqrt_le_left zero_le_one).mpr (by simpa using hp q)))) (hG q)
    (diffuse_contact hA _ (mixed_smooth I 1 hu) hm)
    (root_diffuse hs (by norm_num) hG' initial_smooth hN hq)
    (root_diffuse hs hr.le hF hu (hn.norm _ ht) hq) hg.pos he

private theorem max_nonneg (hb : 0 ≤ b)
    (hm : ∀ p, F p ^ 2 - b * initial p ≤ F q ^ 2 - b * initial q) :
    0 ≤ F q ^ 2 - b * initial q := by
  by_contra! h
  let d := -(F q ^ 2 - b * initial q)
  have hd : 0 < d := neg_pos.mpr h
  obtain ⟨p, hp⟩ := NormedSpace.exists_lt_norm ℝ Phase (b / d)
  have hk : d ≤ b * initial p := by unfold d; linarith only [hm p, sq_nonneg (F p)]
  have hl := (div_lt_iff₀ hd).mp hp
  refine hl.not_ge ((mul_le_mul_of_nonneg_left hk (norm_nonneg p)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hb (Uniqueness.norm_mul_P_le_one p)

/-- First contact cannot occur where the scaled norm is already strong. -/
theorem negative_far (hn : Estimates ε g) (hr : 10 ^ 16 ≤ r)
    (I : Word 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hq : 1 ≤ (1 - t) * D (bracket q.2)) :
    mixed I 1 (g t) q ^ 2 - height r t * initial q < 0 := by
  have h := far_le (sub_pos.mpr ht.2) (hn.norm t ht) I hq
  have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow, Real.sq_sqrt (P_pos _ _).le] at hs
  have hc : (2 * (10 : ℝ) ^ 13) ^ 2 < height r t := by
    apply lt_of_lt_of_le _ (height_bounds r ht).1
    linarith only [pow_le_pow_left₀ (by positivity) hr 2]
  exact sub_neg.mpr (hs.trans_lt (mul_lt_mul_of_pos_right hc (P_pos _ _)))

/-- Each successful application reduces the global constant r by a
factor of two. Decay of P permits comparison on the whole phase space. -/
theorem halve (hg : Controlled ε C g) (hn : Estimates ε g)
    (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹) (hr : 10 ^ 16 ≤ r) (I : Word 1)
    (hF : ∀ t ∈ Ico (0 : ℝ) 1, ∀ p : Phase, |mixed I 1 (g t) p| ≤ r * √(P p.1 p.2))
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g T) q| ≤ r / 2 * √(P q.1 q.2) := by
  let u := fun t p => mixed I 1 (g t) p ^ 2 - height r t * initial p
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hc : ContinuousOn (fun z : ℝ × Phase => u z.1 z.2) (Icc 0 T ×ˢ univ) := by
    have hh : Continuous (height r) := by unfold height rateTime; fun_prop
    exact ((mixed_continuousOn (hg.joint _ hT) I 1).pow 2).sub
      (((hh.comp continuous_fst).mul (initial_smooth.continuous.comp continuous_snd)).continuousOn)
  have hi (p : Phase) : u 0 p ≤ 0 :=
    (negative_far (q := p) hn hr I ⟨le_rfl, zero_lt_one⟩
      (by simpa using one_le_D (one_le_bracket p.2))).le
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (p : Phase) : u t p ≤ r ^ 2 * P p.1 p.2 := by
    have ht' := Uniqueness.before hT ht
    have hh := (by positivity : 0 ≤ r ^ 2 / 16).trans (height_bounds r ht').1
    refine (sub_le_self _ (mul_nonneg hh (P_pos p.1 p.2).le)).trans ?_
    simpa only [mul_pow, Real.sq_sqrt (P_pos _ _).le] using
      sq_le_sq.mpr ((hF t ht' p).trans (le_abs_self _))
  have hd (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (p : Phase) (hm : ∀ z, u t z ≤ u t p) :
      ∃ d, HasDerivWithinAt (fun r => u r p) d (Icc 0 T) t ∧ d < 0 := by
    have ht' := Uniqueness.before hT ⟨ht.1.le,ht.2⟩
    have hh := (by positivity : 0 ≤ r ^ 2 / 16).trans (height_bounds r ht').1
    have hp : (1 - t) * D (bracket p.2) ≤ 1 := by
      exact le_of_not_gt fun h =>
        (negative_far hn hr I ht' h.le).not_ge (max_nonneg hh hm)
    have hf := ((hg.dt I 1 t ht' p).fun_pow 2).sub
      ((height_deriv r ht'.2).mul_const (initial p)).hasDerivWithinAt
    refine ⟨_, hf.mono (fun _ hx => Uniqueness.before hT hx), sub_neg.mpr ?_⟩
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      peak hg hn he hr' I ht' (hF t ht') hp hm
  have hh := Uniqueness.compare_decay hc hi (sq_nonneg r) hu hd T ⟨hT.1, le_rfl⟩ q
  rw [← abs_of_nonneg (by positivity : 0 ≤ r / 2 * √(P q.1 q.2)), ← sq_le_sq, mul_pow,
    Real.sq_sqrt (P_pos _ _).le, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact (sub_nonpos.mp hh).trans
    (mul_le_mul_of_nonneg_right (height_bounds r hT).2 (P_pos q.1 q.2).le)

end Landau.Numeric.Streaming
