module

public import Landau.Construction.Estimates
public import Landau.Bernstein.Words
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integrating the equation along a characteristic

Section 4.1, (1.3) (`eq:profile`), and §4.3, the pure Z derivative
estimate preceding (4.1) (`eq:crude`). The weight R⁻¹ᐟ² in (3.2) can
be retained throughout the time integral. We use the exact primitive
`rateTime` and obtain a factor of three independently of the velocity.
-/

@[expose] public section
noncomputable section
open Set

namespace Landau

/-- Primitive vanishing at zero for the cost 1 + (1−t)⁻¹ᐟ². -/
def rateTime (t : ℝ) : ℝ := t + 2 * (1 - Real.sqrt (1 - t))

/-- Normalisation at the initial time. -/
@[simp] theorem rateTime_zero : rateTime 0 = 0 := by simp [rateTime]

/-- The primitive remains bounded at the singular endpoint. -/
theorem rateTime_le {t : ℝ} (ht : t ≤ 1) : rateTime t ≤ 3 := by
  unfold rateTime
  linarith [Real.sqrt_nonneg (1 - t)]

/-- Differentiating the spatially uniform temporal majorant. -/
theorem rateTime_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt rateTime (1 + (1 - t) ^ (-(1 / 2 : ℝ))) t := by
  have hs := sub_pos.mpr ht
  have hd := ((hasDerivAt_id' t).const_sub 1).sqrt hs.ne'
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  convert (hasDerivAt_id' t).add ((hd.const_sub 1).const_mul 2) using 1
  · rfl
  · ring

/-- Comparison of two functions by integrating an absolute derivative bound.
This form includes the left endpoint, with a right derivative there. -/
theorem abs_sub_le_of_deriv_bound {S : Set ℝ} (hS : Convex ℝ S)
    {f g df dg : ℝ → ℝ} (hf : ∀ t ∈ S, HasDerivWithinAt f (df t) S t)
    (hg : ∀ t ∈ S, HasDerivWithinAt g (dg t) S t)
    (hle : ∀ t ∈ S, |df t| ≤ dg t)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    |f b - f a| ≤ g b - g a := by
  have plus : MonotoneOn (fun t => g t + f t) S := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hS (f' := fun t => dg t + df t)
      (fun t ht => ((hg t ht).add (hf t ht)).continuousWithinAt)
      (fun t ht => ((hg t (interior_subset ht)).add (hf t (interior_subset ht))).mono
        interior_subset) ?_
    exact fun t ht => by linarith only [(abs_le.mp (hle t (interior_subset ht))).1]
  have minus : MonotoneOn (fun t => g t - f t) S := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hS (f' := fun t => dg t - df t)
      (fun t ht => ((hg t ht).sub (hf t ht)).continuousWithinAt)
      (fun t ht => ((hg t (interior_subset ht)).sub (hf t (interior_subset ht))).mono
        interior_subset) ?_
    exact fun t ht => sub_nonneg.mpr (abs_le.mp (hle t (interior_subset ht))).2
  have hp := plus ha hb hab
  have hm := minus ha hb hab
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The constant controlling each derivative order can be taken positive. -/
theorem const_pos (n : ℕ) : 0 < C n := zero_lt_one.trans_le (hg.one_le n)

/-- Integration of (3.2) for any pure velocity word, at two arbitrary times. -/
theorem crude_zero_diff {n : ℕ} (I : Word n) (hI : wCount I = 0) {a b : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hab : a ≤ b) (q : Phase) :
    |mixed I 1 (g b) q - mixed I 1 (g a) q| ≤
      C n * ε * P q.1 q.2 * bracket q.2 ^ (-(1/2:ℝ)) * (rateTime b - rateTime a) := by
  let A := C n * ε * P q.1 q.2
  let B := A * bracket q.2 ^ (-(1 / 2 : ℝ))
  have hA : 0 < A := mul_pos (mul_pos (hg.const_pos _) hg.pos) (P_pos _ _)
  change _ ≤ B * _
  rw [mul_sub]
  refine abs_sub_le_of_deriv_bound (convex_Ico _ _)
    (f := fun t => mixed I 1 (g t) q) (g := fun t => B * rateTime t)
    (df := fun t => mixed I 1 (movingRhs ε (1 - t) (g t)) q)
    (dg := fun t => B * (1 + (1 - t) ^ (-(1 / 2 : ℝ))))
    (fun t ht => hg.dt I 1 t ht q)
    (fun _ ht => ((rateTime_deriv ht.2).const_mul B).hasDerivWithinAt)
    ?_ ha hb hab
  intro t ht
  have h := hg.rhs I t ht q
  rw [Bernstein.mixed_eq_pow I (1 - t), hI, pow_zero, one_mul, weight, pow_zero, mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le).trans_eq
    (mul_assoc _ _ _).symm)

/-- R⁻¹ᐟ² gain over the entire pre-focusing interval, for every pure Z word. -/
theorem crude_zero {n : ℕ} (I : Word n) (hI : wCount I = 0) (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g t) q - mixed I 1 initial q| ≤
      3 * C n * ε * P q.1 q.2 * bracket q.2 ^ (-(1/2:ℝ)) := by
  have h := hg.crude_zero_diff I hI ⟨le_rfl, zero_lt_one⟩ ht ht.1 q
  rw [hg.initial_eq, rateTime_zero, sub_zero] at h
  have hpos := mul_pos (mul_pos (mul_pos (hg.const_pos n) hg.pos) (P_pos q.1 q.2))
    (Real.rpow_pos_of_pos (bracket_pos q.2) (-(1/2:ℝ)))
  exact h.trans ((mul_le_mul_of_nonneg_left (rateTime_le ht.2.le) hpos.le).trans_eq (by ring))

/-- Relative error in the original variables, with the same constant for all x,v. -/
theorem profile : ProfileBound ε (3 * C 0) (physical ε g) := by
  intro t ht x v
  let q : Phase := (x + (1 - t) • v, v)
  have h := hg.crude_zero (n := 0) Fin.elim0 (by simp [wCount]) t ht q
  simp only [mixed, iteratedFDeriv_zero_apply, initial] at h
  have hp := P_pos q.1 q.2
  change |ε * g t q / (ε * P q.1 q.2) - 1| ≤ _
  rw [mul_div_mul_left _ _ hg.pos.ne', div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h.trans_eq (by dsimp [q]; ring)

/-- The lower bootstrap provides strict positivity everywhere before focusing. -/
theorem positive {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    0 < physical ε g t x v :=
  mul_pos hg.pos ((half_pos (P_pos _ _)).trans_le (hg.lower t ht _))

/-- The physical density starts at exactly the prescribed datum. -/
theorem datum_eq (x v : Vel) : physical ε g 0 x v = datum ε x v := by
  simp [physical, hg.initial_eq, initial, datum]

end Controlled
end Landau
