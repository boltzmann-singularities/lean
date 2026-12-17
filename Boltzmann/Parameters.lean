module

public import Boltzmann.Conventions

/-!
# Exponent bookkeeping for kinetic focusing

In §1 the argument of the ceiling can be negative. Since it is larger
than −1, the natural ceiling gives the correct order even then. The
identities `Parameters.alpha_lt_one` and `Parameters.k_eq_zero_iff`
give the power range and the condition for first-order blow-up.

For `eq:exponent` (3.1) in §3 we fix the admissible auxiliary order to be
(1-α)/4 in the logarithmic case. The lemmas `Parameters.delta_neg`
and `Parameters.delta_eq_alpha` cover the two cases. The final lemmas
also justify the small change of weight used for uniqueness in §6.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

/-- Auxiliary exponent ϛ in the proof of `lem:geometry`. -/
def sigma (p γ s : ℝ) (N : Bool) : ℝ :=
  if N = true ∧ s = 0 then (1 - alpha p γ s) / 4 else s

/-- Dyadic exponent Δ from `eq:exponent`. -/
def delta (p γ s : ℝ) (N : Bool) : ℝ := 3 + γ + 2 * sigma p γ s N + (ell p γ s : ℝ) - p

/-- Before allowing the logarithmic margin, the radial integrand in §2
has degree α − 1, including the volume element. -/
theorem radial_degree (p γ s : ℝ) :
    2 + γ + 2 * s + (k p γ s : ℝ) - p = alpha p γ s - 1 := by
  unfold alpha d
  ring

/-- The power is always nonnegative by the ceiling inequality. -/
theorem alpha_nonneg (p γ s : ℝ) : 0 ≤ alpha p γ s := by
  unfold alpha k
  linarith [Nat.le_ceil (p - 3 - d γ s)]

/-- The logarithmic correction has at most one factor. -/
theorem nu_le_one (N : Bool) (s : ℝ) : nu N s ≤ 1 := by
  unfold nu
  split <;> omega

variable {p γ s : ℝ} {N : Bool}

namespace Parameters

variable (hp : Parameters p γ s N)
include hp

/-- Lower bound on the effective degree. -/
theorem d_gt : -3 < d γ s := by
  unfold d
  linarith [hp.γ_gt, hp.s_nonneg]

/-- Strict upper bound on the effective degree. -/
theorem d_lt : d γ s < 3 := by
  unfold d
  linarith [hp.γ_le, hp.s_lt]

/-- The truncation to a natural ceiling does not change the prescribed order. -/
theorem k_eq_intCeil : (k p γ s : ℤ) = ⌈p - 3 - d γ s⌉ := by
  have h : 0 ≤ ⌈p - 3 - d γ s⌉ := by
    have h1 : (-1 : ℤ) < ⌈p - 3 - d γ s⌉ := by
      rw [Int.lt_ceil]
      push_cast
      linarith [hp.d_lt, hp.p_gt]
    omega
  rw [k, ← Int.ceil_toNat, Int.toNat_of_nonneg h]

/-- Formula for the occurrence of a singular first time derivative. -/
theorem k_eq_zero_iff : k p γ s = 0 ↔ 5 < p ∧ p ≤ 3 + d γ s := by
  rw [k, Nat.ceil_eq_zero]
  constructor
  · exact fun h => ⟨hp.p_gt, by linarith⟩
  · rintro ⟨_, h⟩
    linarith

/-- Order one requires a genuinely non-cutoff kernel with d > 2. -/
theorem k_zero_forces_noncutoff (hk : k p γ s = 0) :
    2 < d γ s ∧ 0 < s ∧ N = true := by
  have hd : 2 < d γ s := by linarith [(hp.k_eq_zero_iff.mp hk).2, hp.p_gt]
  have hs : 0 < s := by unfold d at hd; linarith [hp.γ_le]
  exact ⟨hd, hs, Bool.eq_true_of_not_eq_false (fun hN => hs.ne' (hp.cutoff hN))⟩

/-- Lower bound in §1. -/
theorem alpha_nonneg : 0 ≤ alpha p γ s := by
  rw [alpha, ← Int.cast_natCast, hp.k_eq_intCeil]
  linarith [Int.le_ceil (p - 3 - d γ s)]

/-- The singular power remains locally integrable. -/
theorem alpha_lt_one : alpha p γ s < 1 := by
  rw [alpha, ← Int.cast_natCast, hp.k_eq_intCeil]
  linarith [Int.ceil_lt_add_one (p - 3 - d γ s)]

/-- Nonnegative time weight in §3. -/
theorem eta_nonneg : 0 ≤ eta p γ s := by
  unfold eta
  split <;> linarith [hp.alpha_nonneg]

/-- Integrability margin for the barrier along free lines. -/
theorem eta_lt_one : eta p γ s < 1 := by
  unfold eta
  split <;> linarith [hp.alpha_lt_one]

/-- Nonnegative angular order after allowing the logarithmic margin. -/
theorem sigma_nonneg : 0 ≤ sigma p γ s N := by
  unfold sigma
  split <;> linarith [hp.alpha_lt_one, hp.s_nonneg]

/-- The small-angle Taylor estimate retains a strictly positive gain. -/
theorem sigma_lt_one : sigma p γ s N < 1 := by
  unfold sigma
  split <;> linarith [hp.alpha_nonneg, hp.s_lt]

/-- The auxiliary order is positive for a non-cutoff kernel. -/
theorem sigma_pos (hN : N = true) : 0 < sigma p γ s N := by
  unfold sigma
  split
  · linarith [hp.alpha_lt_one]
  · rename_i h
    exact lt_of_le_of_ne hp.s_nonneg (fun e => h ⟨hN, e.symm⟩)

/-- The angular order vanishes under Grad's condition. -/
theorem sigma_cutoff (hN : N = false) : sigma p γ s N = 0 := by
  simp [sigma, hN, hp.cutoff hN]

/-- The summable case of `eq:exponent`. -/
theorem delta_neg (hk : 1 ≤ k p γ s) : delta p γ s N < 0 := by
  have ha := hp.alpha_lt_one
  unfold delta sigma ell
  rw [Nat.cast_sub hk, Nat.cast_one]
  unfold alpha d at ha
  split
  · rename_i h
    unfold alpha d
    linarith [h.2]
  · linarith

/-- The borderline case of `eq:exponent`. -/
theorem delta_eq_alpha (hk : k p γ s = 0) : delta p γ s N = alpha p γ s := by
  have hs := (hp.k_zero_forces_noncutoff hk).2.1
  simp [delta, sigma, ell, hk, alpha, d, hs.ne', add_assoc]

/-- For k = 0, the weight has a strict margin over the shell exponent. -/
theorem delta_lt_eta : delta p γ s N < eta p γ s := by
  by_cases hk : k p γ s = 0
  · rw [hp.delta_eq_alpha hk, eta, ite_eq_left hk]
    linarith [hp.alpha_lt_one]
  · exact (hp.delta_neg (Nat.one_le_iff_ne_zero.mpr hk)).trans_le hp.eta_nonneg

/-- The unweighted far part of the spatial-drop case always has negative degree. -/
theorem far_degree_neg : 3 + γ + (ell p γ s : ℝ) - p < 0 := by
  by_cases hk : k p γ s = 0
  · simp only [ell, hk, Nat.zero_sub, Nat.cast_zero]
    linarith [hp.γ_le, hp.p_gt]
  · have h := hp.delta_neg (Nat.one_le_iff_ne_zero.mpr hk)
    unfold delta at h
    linarith [hp.sigma_nonneg]

/-- Local-in-time integrability condition for the weak formulation. -/
theorem weak_tail : 2 + γ + 2 * sigma p γ s N < p := by
  linarith [hp.sigma_lt_one, hp.γ_le, hp.p_gt]

/-- The perturbed exponent in §6 is still admissible. -/
theorem weaken {ξ : ℝ} (hξ : ξ < p - 5) : Parameters (p - ξ) γ s N :=
  ⟨by linarith, hp.γ_gt, hp.γ_le, hp.s_nonneg, hp.s_lt, hp.cutoff⟩

/-- The uniqueness proof can choose a strictly positive margin. -/
theorem exists_margin : ∃ ξ : ℝ, 0 < ξ ∧ ξ < p - 5 ∧ ξ < 1 - alpha p γ s := by
  obtain ⟨ξ, h, h'⟩ := exists_between
    (lt_min (sub_pos.mpr hp.p_gt) (sub_pos.mpr hp.alpha_lt_one))
  exact ⟨ξ, h, lt_min_iff.mp h'⟩

/-- The same integer order works for the relaxed envelope W' in §6. -/
theorem k_weaken {ξ : ℝ} (hξ : 0 < ξ) (hξp : ξ < p - 5) (hξa : ξ < 1 - alpha p γ s) :
    k (p - ξ) γ s = k p γ s := by
  have ha := hp.alpha_nonneg
  unfold alpha at ha hξa
  have he : ⌈p - ξ - 3 - d γ s⌉ = (k p γ s : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    constructor <;> linarith
  exact Int.ofNat_injective (((hp.weaken hξp).k_eq_intCeil).trans he)

/-- Exact loss in the fractional exponent when replacing W by W'. -/
theorem alpha_weaken {ξ : ℝ} (hξ : 0 < ξ) (hξp : ξ < p - 5) (hξa : ξ < 1 - alpha p γ s) :
    alpha (p - ξ) γ s = alpha p γ s + ξ := by
  rw [alpha, hp.k_weaken hξ hξp hξa, alpha]
  ring

end Parameters
end Boltzmann
