module

public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Regularity.SharpWeights
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# A high velocity weight in collisions with a slow partner

In the continuation criterion in Remark 3 (`rem:schwartz`), the part of
the gain involving a small outgoing velocity must be absorbed by the loss.
If the outgoing partner z is much slower than v, compare the high weights
at the other outgoing velocity and at v. The factor left over is integrable
in the ratio of the incoming relative speed to the distance from z to v.
The main estimate is `slow_partner_gain`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup

private theorem slow_partner_weight {V Z U a r : ℝ} {n : ℕ} (hn : 256 ≤ n)
    (hV : 0 < V) (hZ : 0 < Z) (hsmall : (10 * n : ℝ) * Z < V)
    (ha : V ≤ 2 * a) (hr : a ≤ r)
    (hu : V ^ 2 - 2 * Z ^ 2 + (r ^ 2 - a ^ 2) / 2 ≤ U ^ 2) :
    V ^ (2 * n) * (1 + (r / a - 1) / 4) ^ n ≤ 2 * U ^ (2 * n) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have ha' : 0 < a := by linarith
  let q := 1 + (r / a - 1) / 4
  have hq : 1 ≤ q := by
    have h := (one_le_div ha').mpr hr
    unfold q
    linarith
  have hvz : 2 * Z ^ 2 ≤ V ^ 2 / (2 * n) := by
    rw [le_div_iff₀ (by positivity : 0 < (2 * n : ℝ))]
    have h₁ : 2 * Z ≤ V := by nlinarith
    exact le_trans (b := (2 * Z) * (2 * n * Z)) (by apply le_of_eq; ring)
      (by rw [sq]; exact mul_le_mul h₁ (by nlinarith) (by positivity) hV.le)
  have hvq : V ^ 2 * ((r / a - 1) / 4) ≤ (r ^ 2 - a ^ 2) / 2 := by
    calc
      _ ≤ (2 * a) ^ 2 * ((r / a - 1) / 4) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV.le ha _)
          (div_nonneg (sub_nonneg.mpr ((one_le_div ha').mpr hr)) (by norm_num))
      _ = a * (r - a) := by field_simp; ring
      _ ≤ _ := by nlinarith [sq_nonneg (r - a)]
  let d := -(1 / (2 * (n : ℝ)))
  have hd : -(1/2 : ℝ) ≤ d := by
    unfold d
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpow : 1 / 2 ≤ (1 + d) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ d by linarith) n)
    apply le_of_eq
    unfold d
    field_simp
    ring
  have hbase : (1 + d) * (V ^ 2 * q) ≤ U ^ 2 := by
    have he : d * (V ^ 2 * q) ≤ -(V ^ 2 / (2 * n)) := by
      calc
        _ ≤ d * (V ^ 2 * 1) := mul_le_mul_of_nonpos_left
          (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by unfold d; exact neg_nonpos.mpr (by positivity))
        _ = _ := by unfold d; ring
    have hq' : V ^ 2 * q ≤ V ^ 2 + (r ^ 2 - a ^ 2) / 2 := by
      unfold q
      linarith
    linarith
  have hx := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 + d)
    (mul_nonneg (sq_nonneg V) (by linarith : 0 ≤ q))) hbase n
  rw [mul_pow] at hx
  have hy := (mul_le_mul_of_nonneg_right hpow
    (pow_nonneg (mul_nonneg (sq_nonneg V) (by linarith : 0 ≤ q)) n)).trans hx
  rw [mul_pow, ← pow_mul, ← pow_mul] at hy
  change V ^ (2 * n) * q ^ n ≤ _
  linarith

private theorem slow_partner_geometry (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    let z := postW v w σ
    let u := postV v w σ
    ‖z - v‖ ≤ ‖v - w‖ ∧
    bracket v ^ 2 - 2 * bracket z ^ 2 + (‖v - w‖ ^ 2 - ‖z - v‖ ^ 2) / 2 ≤
      bracket u ^ 2 := by
  intro z u
  have hs := shifted_energy (-v) v w σ 1 hσ
  simp only [one_smul, neg_add_cancel, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, neg_add_eq_sub] at hs
  have he : ‖w - z‖ ^ 2 + ‖z - v‖ ^ 2 = ‖v - w‖ ^ 2 := by
    have h : w - z = u - v := by
      have hx : u + z = v + w := collision_momentum v w σ
      rw [show w = u + z - v by rw [hx]; abel]
      abel
    rw [h, norm_sub_rev v w]
    exact hs
  have ht : ‖w - z‖ ^ 2 ≤ (‖w‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
  constructor
  · nlinarith only [he, sq_nonneg ‖w - z‖, norm_nonneg (v - w), norm_nonneg (z - v)]
  · have hu : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := collision_energy v w σ hσ
    rw [bracket_sq, bracket_sq, bracket_sq]
    nlinarith only [he, hu, ht, sq_nonneg (‖w‖ - ‖z‖)]

/-- The radial majorant attached to the outgoing partner `z`. Its
integral uses at most half the collision frequency. -/
def slowPartner (k : Kernel) (f : Vel → ℝ) (v w z : Vel) : ℝ :=
  f z * ‖z - v‖ ^ k.γ * 8 * ((1 + (‖v - w‖ / ‖z - v‖ - 1) / 4) ^ 255)⁻¹

/-- The majorant remains nonnegative at the degenerate configuration `z = v`. -/
theorem slowPartner_nonneg (k : Kernel) {f : Vel → ℝ} (hf : ∀ z, 0 ≤ f z) (v w z : Vel) :
    0 ≤ slowPartner k f v w z := by
  have hp : 0 ≤ 1 + (‖v - w‖ / ‖z - v‖ - 1) / 4 := by
    linarith [div_nonneg (norm_nonneg (v - w)) (norm_nonneg (z - v))]
  exact mul_nonneg (mul_nonneg (mul_nonneg (hf z)
    (Real.rpow_nonneg (norm_nonneg _) _)) (by norm_num)) (inv_nonneg.mpr (pow_nonneg hp _))

private theorem slow_partner_factor (k : Kernel) {r a : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    r ^ k.γ ≤ 4 * (1 + (r / a - 1) / 4) * a ^ k.γ := by
  have h := Real.rpow_le_self_of_one_le ((one_le_div ha).mpr hr) k.le_one
  rw [Real.div_rpow (ha.le.trans hr) ha.le] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ha _)).mp (h.trans (by linarith))

/-- For a slow outgoing partner, bound the other factor by its high
velocity weight. The loss coefficient in the comparison is independent
of the exponent, uniformly for large enough exponents. -/
theorem slow_partner_gain (k : Kernel) {n : ℕ} (hn : 256 ≤ n) {f : Vel → ℝ}
    {A : ℝ} (hf : ∀ z, 0 ≤ f z) (hA : ∀ u, bracket u ^ (2*n) * f u ≤ A)
    (v w σ : Vel) (hσ : ‖σ‖ = 1)
    (hsmall : (10 * n : ℝ) * bracket (postW v w σ) < bracket v) :
    bracket v ^ (2*n) * (‖v - w‖ ^ k.γ * (f (postV v w σ) * f (postW v w σ))) ≤
      A * slowPartner k f v w (postW v w σ) := by
  let z := postW v w σ
  let u := postV v w σ
  let a := ‖z - v‖
  let r := ‖v - w‖
  let q := 1 + (r / a - 1) / 4
  have hV := bracket_pos v
  have hZ := bracket_pos z
  have ha : bracket v ≤ 2 * a := by
    have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h₂ : ‖v‖ ≤ a + ‖z‖ := by
      unfold a
      rw [norm_sub_rev]
      exact norm_le_norm_sub_add v z
    change (10 * n : ℝ) * bracket z < bracket v at hsmall
    linarith only [hsmall, Regular.bracket_one z, Regular.norm_le_bracket z,
      Regular.bracket_le_norm v, h₂, mul_le_mul_of_nonneg_right h₁ hZ.le, hZ]
  have hapos : 0 < a := by linarith
  obtain ⟨hr,hu⟩ := slow_partner_geometry v w σ hσ
  have hq : 1 ≤ q := by
    unfold q
    linarith only [(one_le_div hapos).mpr (show a ≤ r from hr)]
  have hq₀ : 0 < q := by linarith
  have hpow : bracket v ^ (2*n) * q ^ 256 ≤ 2 * bracket u ^ (2*n) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hn) (pow_nonneg hV.le _)).trans
      (slow_partner_weight hn hV hZ hsmall ha hr hu)
  have hk : r ^ k.γ ≤ 4 * q * a ^ k.γ := slow_partner_factor k hapos hr
  change bracket v ^ (2*n) * (r ^ k.γ * (f u * f z)) ≤
    A * (f z * a ^ k.γ * 8 * (q ^ 255)⁻¹)
  rw [← mul_assoc A, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq₀ _)]
  have hfg : 0 ≤ f u * f z := mul_nonneg (hf _) (hf _)
  calc
    _ ≤ bracket v ^ (2*n) * ((4 * q * a ^ k.γ) * (f u * f z)) * q ^ 255 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk hfg) (pow_nonneg hV.le _)) (pow_nonneg hq₀.le _)
    _ = bracket v ^ (2*n) * q ^ 256 * (4 * a ^ k.γ * (f u * f z)) := by
      rw [show q ^ 256 = q ^ 255 * q from pow_succ q 255]
      generalize q ^ 255 = b
      ring
    _ ≤ 2 * bracket u ^ (2*n) * (4 * a ^ k.γ * (f u * f z)) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity) hfg)
    _ = bracket u ^ (2*n) * f u * (f z * a ^ k.γ * 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA u)
      (mul_nonneg (mul_nonneg (hf z) (by positivity)) (by norm_num))

end BoltzmannBlowup
