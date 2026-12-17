module

public import Boltzmann.Parameters
public import Boltzmann.Radial.Average

/-!
# Orders, examples and the failure of time `H^{k+1}`

The choices after `theo:main` in §1 and after `eq:radial` in §2 are
instances of a single construction for a target power `a ∈ [0,1)`.
`firstOrder_isLeast` gives the actual minimum over all `p > 5`.
`halfPower_not_memTimeSobolev` gives the `q = 2` counterexample once
the hypotheses of the main theorem hold. The floors in the manuscript
are integer floors, including when their arguments are negative.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set

/-- The regularity order selected to attain the prescribed power `a`. -/
def targetOrder (γ s a : ℝ) : ℕ := ⌊3 + a - d γ s⌋₊

/-- Decay exponent attaining the specified singular power. -/
def targetPower (γ s a : ℝ) : ℝ := 3 + d γ s + targetOrder γ s a - a

variable {γ s a p : ℝ} {N : Bool}

/-- The formula with integer floor, without truncating a negative floor to zero. -/
theorem targetOrder_eq (hd : d γ s < 3) (ha : 0 ≤ a) :
    (targetOrder γ s a : ℤ) = 1 + ⌊2 + a - d γ s⌋ := by
  have h0 : 0 ≤ 3 + a - d γ s := by linarith
  have he : (targetOrder γ s a : ℤ) = ⌊3 + a - d γ s⌋ := by
    rw [eq_comm, Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
  rw [he, show 3 + a - d γ s = (2 + a - d γ s) + 1 by ring, Int.floor_add_one, add_comm]

/-- The selected datum has energy-finite decay and ceiling six. -/
theorem targetPower_mem (hd : d γ s < 3) (ha : 0 ≤ a) : targetPower γ s a ∈ Ioc 5 6 := by
  have h0 : 0 ≤ 3 + a - d γ s := by linarith
  unfold targetPower targetOrder
  constructor <;> linarith [Nat.floor_le h0, Nat.lt_floor_add_one (3 + a - d γ s)]

/-- Changing the decay to this target preserves all parameter assumptions. -/
theorem Parameters.target (hp : Parameters p γ s N) (ha : 0 ≤ a) :
    Parameters (targetPower γ s a) γ s N :=
  ⟨(targetPower_mem hp.d_lt ha).1, hp.γ_gt, hp.γ_le, hp.s_nonneg, hp.s_lt, hp.cutoff⟩

/-- The ceiling in the time regularity order gives back the chosen integer. -/
theorem k_targetPower (γ s : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    k (targetPower γ s a) γ s = targetOrder γ s a := by
  unfold k targetPower
  refine le_antisymm (Nat.ceil_le.2 (by linarith)) ?_
  by_contra! h
  have h' := Nat.succ_le_iff.mpr h
  have h'' := Nat.cast_le (α := ℝ) |>.mpr h'
  rw [Nat.cast_succ] at h''
  linarith [Nat.le_ceil (3 + d γ s + (targetOrder γ s a : ℝ) - a - 3 - d γ s)]

/-- The singular power is exactly the prescribed real value. -/
theorem alpha_targetPower (γ s : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    alpha (targetPower γ s a) γ s = a := by
  rw [alpha, k_targetPower γ s ha ha1]
  unfold targetPower
  ring

/-- The numerical tilt of this family is eight. -/
theorem tilt_targetPower (hd : d γ s < 3) (ha : 0 ≤ a) :
    tilt (targetPower γ s a) = 8 := by
  have he : ⌈targetPower γ s a⌉₊ = 6 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    exact targetPower_mem hd ha
  rw [tilt, he, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

/-- With `a = 0` the prescribed order is minimal over all admissible tail powers. -/
theorem firstOrder_isLeast (hd : d γ s < 3) :
    IsLeast {j : ℕ | ∃ p : ℝ, 5 < p ∧ k p γ s + 1 = j} (targetOrder γ s 0 + 1) := by
  refine ⟨⟨targetPower γ s 0, (targetPower_mem hd le_rfl).1, ?_⟩, ?_⟩
  · rw [k_targetPower γ s le_rfl zero_lt_one]
  rintro j ⟨p, hp, rfl⟩
  apply Nat.add_le_add_right
  by_contra! h
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_iff.mpr h)
  rw [Nat.cast_succ] at hh
  unfold targetOrder k at hh
  linarith [Nat.floor_le (show 0 ≤ 3 + (0 : ℝ) - d γ s by linarith),
    Nat.le_ceil (p - 3 - d γ s)]

/-- The first singular order is `2 + ⌊2 - d⌋ ≤ 6` throughout the kernel range. -/
theorem Parameters.firstOrder (hp : Parameters p γ s N) :
    ((targetOrder γ s 0 + 1 : ℕ) : ℤ) = 2 + ⌊2 - d γ s⌋ ∧ targetOrder γ s 0 + 1 ≤ 6 := by
  constructor
  · rw [Nat.cast_add, Nat.cast_one, targetOrder_eq hp.d_lt le_rfl, add_zero]
    ring
  · have h : (targetOrder γ s 0 : ℝ) < 6 := by
      unfold targetOrder
      linarith [hp.d_gt, Nat.floor_le (show 0 ≤ 3 + (0 : ℝ) - d γ s by linarith [hp.d_lt])]
    have : targetOrder γ s 0 < 6 := by exact_mod_cast h
    omega

/-- Inverse power laws give the effective exponent `1 - 2s`. -/
theorem d_inverse_power (s : ℝ) : d (1 - 4 * s) s = 1 - 2 * s := by
  unfold d
  ring

/-- First time derivative blow-up by this construction is excluded for inverse power laws. -/
theorem Parameters.inverse_power_order (hp : Parameters p (1 - 4 * s) s N) :
    1 ≤ k p (1 - 4 * s) s := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  have he := (hp.k_zero_forces_noncutoff h).1
  rw [d_inverse_power] at he
  linarith [hp.s_nonneg]

/-- Hard spheres give lowest singular order three. -/
theorem hard_sphere_order : targetOrder 1 0 0 + 1 = 3 := by
  norm_num [targetOrder, d]

/-- The constant-kernel numerical exponents give order four. -/
theorem maxwell_zero_order : targetOrder 0 0 0 + 1 = 4 := by
  norm_num [targetOrder, d]

/-- The range `0 < s ≤ 1/2` for Maxwell molecules gives order three. -/
theorem maxwell_low_order (hs : 0 < s) (hs' : s ≤ 1 / 2) : targetOrder 0 s 0 + 1 = 3 := by
  suffices targetOrder 0 s 0 = 2 by omega
  rw [targetOrder, Nat.floor_eq_iff' (by norm_num), d]
  push_cast
  constructor <;> linarith

/-- The range `1/2 < s < 1` for Maxwell molecules gives order two. -/
theorem maxwell_high_order (hs : 1 / 2 < s) (hs' : s < 1) : targetOrder 0 s 0 + 1 = 2 := by
  suffices targetOrder 0 s 0 = 1 by omega
  rw [targetOrder, Nat.floor_eq_iff' (by norm_num), d]
  push_cast
  constructor <;> linarith

/-- At `p = 21/4`, `s = 3/4`, the Maxwell example has a quarter-power rate at order two. -/
theorem quarter_rate_maxwell :
    k (21 / 4) 0 (3 / 4) + 1 = 2 ∧
    ∀ u, rate (alpha (21 / 4) 0 (3 / 4)) (nu true (3 / 4)) u = u ^ (-(1 / 4) : ℝ) := by
  have hk : k (21 / 4) 0 (3 / 4) = 1 := by
    rw [k, Nat.ceil_eq_iff (by norm_num), d]
    norm_num
  norm_num [rate, hk, alpha, nu, d]

/-- For `γ = 1` the same data give this rate at order one. -/
theorem quarter_rate_hard :
    k (21 / 4) 1 (3 / 4) + 1 = 1 ∧
    ∀ u, rate (alpha (21 / 4) 1 (3 / 4)) (nu true (3 / 4)) u = u ^ (-(1 / 4) : ℝ) := by
  have hk : k (21 / 4) 1 (3 / 4) = 0 := by
    rw [k, Nat.ceil_eq_zero, d]
    norm_num
  norm_num [rate, hk, alpha, nu, d]

/-- The fixed tail `p = 6` produces the order stated in §1. -/
theorem order_six (γ s : ℝ) : k 6 γ s + 1 = 1 + ⌈3 - d γ s⌉₊ := by
  rw [k, show (6 : ℝ) - 3 = 3 by norm_num, add_comm]

/-- In the very soft range the fixed choice `p = 6` gives order seven. -/
theorem order_seven (h : d γ s ∈ Ioo (-3) (-2)) : k 6 γ s + 1 = 7 := by
  have hk : ⌈3 - d γ s⌉₊ = 6 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith [h.1, h.2]
  rw [order_six, hk]

/-- The choice of exponent after `eq:radial` gives a half power. -/
theorem halfPower_example (hd : d γ s < 3) :
    targetPower γ s (1 / 2) ∈ Ioc 5 6 ∧
    (k (targetPower γ s (1 / 2)) γ s : ℤ) = 1 + ⌊5 / 2 - d γ s⌋ ∧
    alpha (targetPower γ s (1 / 2)) γ s = 1 / 2 := by
  refine ⟨targetPower_mem hd (by norm_num), ?_, alpha_targetPower γ s (by norm_num) (by norm_num)⟩
  rw [k_targetPower γ s (by norm_num) (by norm_num), targetOrder_eq hd (by norm_num),
    show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num]

/-- At the half-power example from §2, the observable fails to be in the time
Sobolev space with exponent two and order `k + 1`. -/
theorem halfPower_not_memTimeSobolev {f : Gas} {ε δ c C : ℝ} {n : ℕ} {ψ : Vel × Vel → ℝ}
    (h : Blowup (alpha (targetPower γ s (1 / 2)) γ s) n
      (k (targetPower γ s (1 / 2)) γ s) ε δ c C f)
    (hf : SmoothOffFocus f) (hr : PhaseRegular (k (targetPower γ s (1 / 2)) γ s) f)
    (hε : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C) (hψ : PhaseTest δ ψ) :
    ¬ MemTimeSobolev (k (targetPower γ s (1 / 2)) γ s + 1) 2 (phaseMean ψ f) := by
  rw [h.memTimeSobolev_phaseMean_iff hf hr (alpha_nonneg _ _ _) hε hc hC hψ (by norm_num),
    alpha_targetPower γ s (by norm_num) (by norm_num)]
  norm_num

end Boltzmann
