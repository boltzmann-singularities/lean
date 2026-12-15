module

public import BoltzmannBlowup.Fluid.Pulse.Scale
public import BoltzmannBlowup.Fluid.Lift.API

/-!
# Slow growth of the constants in the lift estimates

For `eq:liftdecay` and `eq:net` we fix one sufficiently large decay
power. The required derivative orders still range over all natural
numbers. The cost of a packet includes both ordinary and simultaneous
derivatives. `Packets` describes the resulting slow growth, and
`Ready` is a local condition for an admissible shell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

open Lift

/-- Product weight retained from the two anisotropic decay estimates. -/
def jetWeight (n : ℕ) (y z : Vel) : ℝ :=
  bracket (transverse z y)^(-(4096:ℝ)) * bracket (sc n (-κ) • y)^(-(4096:ℝ))

/-- Both weights in the estimate are positive. -/
theorem jetWeight_pos (n : ℕ) (y z : Vel) : 0 < jetWeight n y z :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- Joint cost for the two estimates of order j for a packet. -/
def price (P : Packet) (j : ℕ) : ℝ :=
  max (P.bound j 4096).choose (P.joint_bound j 4096).choose

/-- The bound at a scale where the ordinary derivative constant is admissible. -/
theorem ordinary_price {P : Packet} {n : ℕ} (h : P.K₀ ≤ sc n κ)
    {j : ℕ} {C : ℝ} (hc : price P j ≤ C) (y z : Vel) :
    ‖iteratedFDeriv ℝ j (P.A (sc n κ)) (y,z)‖ ≤
      C * sc n (-4*κ) * jetWeight n y z := by
  have hb := (P.bound j 4096).choose_spec.2 _ h y z
  rw [sc_rpow, sc_inv, mul_assoc (_ * sc n _), mul_comm κ] at hb
  simp only [Nat.cast_ofNat] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) (sc_nonneg _ _))
    (jetWeight_pos _ _ _).le)

/-- The bound at a scale where the simultaneous derivative constant is admissible. -/
theorem joint_price {P : Packet} {n : ℕ} (h : P.K₀ ≤ sc n κ)
    {j : ℕ} {C : ℝ} (hc : price P j ≤ C) (y z : Vel) :
    ‖iteratedFDeriv ℝ j (fun p : (Vel →L[ℝ] Vel) × Vel =>
      P.A (sc n κ) (y + p.1 y, z + p.1 z + p.2)) 0‖ ≤
      C * sc n (-4*κ) * jetWeight n y z := by
  have hb := (P.joint_bound j 4096).choose_spec.2 _ h y z
  rw [sc_rpow, sc_inv, mul_assoc (_ * sc n _), mul_comm κ] at hb
  simp only [Nat.cast_ofNat] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hc) (sc_nonneg _ _))
    (jetWeight_pos _ _ _).le)

/-- A family with slowly growing derivative estimates, eventually admissible
at the geometric velocity scales. -/
structure Packets where
  /-- One lift at each shell. -/
  P : ℕ → Packet
  /-- Eventually the geometric speed exceeds the support threshold. -/
  admissible : ∀ᶠ n in atTop, (P n).K₀ ≤ sc n κ
  /-- The allowed growth is uniform for every fixed derivative order. -/
  growth : ∀ j : ℕ, ∀ᶠ n in atTop, price (P n) j ≤ sc n γ

/-- Pointwise admissibility and the two low-order estimates. -/
structure Ready (S : Packets) (n : ℕ) : Prop where
  /-- Admissibility of the chosen speed. -/
  speed : (S.P n).K₀ ≤ sc n κ
  /-- Bound for the size of the signed part. -/
  zero : price (S.P n) 0 ≤ sc n γ
  /-- Bound for its first derivatives. -/
  one : price (S.P n) 1 ≤ sc n γ

/-- All large shells are ready. -/
theorem Packets.eventually_ready (S : Packets) : ∀ᶠ n in atTop, Ready S n := by
  filter_upwards [S.admissible, S.growth 0, S.growth 1] with n h h₀ h₁
  exact ⟨h, h₀, h₁⟩

/-- Constants for a fixed finite range of derivatives are uniform up to
the permitted small power, including finitely many early shells. -/
theorem Packets.uniform (S : Packets) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ∀ j ≤ m, price (S.P n) j ≤ C * sc n γ := by
  have h : ∀ᶠ n in atTop, ∀ j ∈ Iic m, price (S.P n) j ≤ sc n γ :=
    (eventually_all_finite (finite_Iic m)).mpr fun j _ => S.growth j
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let f (p : ℕ × ℕ) := price (S.P p.1) p.2
  obtain ⟨B, hB⟩ := (((finite_Iic N).prod (finite_Iic m)).image f).bddAbove
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun n j hj => ?_⟩
  rcases le_total n N with hn | hn
  · have hp : price (S.P n) j ≤ B := hB (mem_image_of_mem f
      (show (n,j) ∈ Iic N ×ˢ Iic m from ⟨hn,hj⟩))
    exact (hp.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_sc _ (by norm_num [γ])))
  · exact (hN n hn j hj).trans
      (le_mul_of_one_le_left (sc_nonneg _ _) (le_max_left _ _))

end BoltzmannBlowup.Fluid.Pulse
