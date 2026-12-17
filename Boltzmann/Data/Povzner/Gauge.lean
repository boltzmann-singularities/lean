module

public import Boltzmann.Data.Povzner.Jump
public import Boltzmann.Data.Povzner.Mixing

/-!
# Transported brackets under the collision map

In §5, `eq:mom` (5.1), the argument is uniform under a common translation and
dilation. The two choices used are x = 0, τ = 1 for velocity moments and τ = 1 − t
for the free transport variable. The identities below include coincident incoming
velocities and τ = 0.

The main estimates are `gauge_post_sq`, `fluctuation_sq` and `gauge_post_sum`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory
open scoped RealInnerProductSpace

/-- Bracket of a translated and dilated velocity. -/
def gauge (x : Vel) (τ : ℝ) (v : Vel) : ℝ := bracket (x + τ • v)

/-- Even powers suffice to control every desired real moment. -/
def power (n : ℕ) (x : Vel) (τ : ℝ) (v : Vel) : ℝ := gauge x τ v ^ (2 * n + 4)

/-- The velocity bracket as a special case. -/
theorem gauge_velocity (v : Vel) : gauge 0 1 v = bracket v := by
  simp [gauge]

/-- The transported spatial bracket as a special case. -/
theorem gauge_spatial (t : ℝ) (x v : Vel) : gauge x (1 - t) v = H t x v := rfl

/-- A useful algebraic form of the even powers. -/
theorem power_eq (n : ℕ) (x : Vel) (τ : ℝ) (v : Vel) :
    power n x τ v = (gauge x τ v ^ 2) ^ (n + 2) := by
  rw [← pow_mul, power, Nat.mul_add]

/-- Fraction of the incoming squared brackets exchanged by deterministic mixing. -/
def fraction (ρ : ℝ) : ℝ := ρ ^ 2 / (1 + ρ ^ 2)

/-- Bounds on the mixing fraction, valid on the whole line. -/
theorem fraction_bounds (ρ : ℝ) :
    0 ≤ fraction ρ ∧ fraction ρ ≤ 1 ∧ fraction ρ ≤ ρ ^ 2 := by
  have h : 1 ≤ 1 + ρ ^ 2 := le_add_of_nonneg_right (sq_nonneg ρ)
  unfold fraction
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left zero_le_one), div_le_self (sq_nonneg ρ) h⟩

/-- Scalar coefficient of the transverse displacement. -/
def amplitude (τ ρ : ℝ) (v w : Vel) : ℝ := τ * ‖v - w‖ * (ρ / (1 + ρ ^ 2))

/-- The transverse coefficient carries a full factor sin²(θ/2)cos²(θ/2)
after squaring. -/
theorem amplitude_sq (x v w : Vel) (τ ρ : ℝ) :
    amplitude τ ρ v w ^ 2 =
      fraction ρ * (1 - fraction ρ) * ‖x + τ • v - (x + τ • w)‖ ^ 2 := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold amplitude fraction
  field_simp
  ring

/-- Oscillating part of the outgoing squared bracket. -/
def fluctuation (x v w : Vel) (τ ρ : ℝ) (ω : Vel) : ℝ :=
  2 * amplitude τ ρ v w * ⟪x + τ • w, ω⟫

private theorem postV_eq (x v w ω : Vel) (τ ρ : ℝ) :
    x + τ • postV v w (scatter (NormedSpace.normalize (v - w)) ρ ω) =
      (1 - fraction ρ) • (x + τ • v) + fraction ρ • (x + τ • w) +
        amplitude τ ρ v w • ω := by
  have hc : (1 - ρ ^ 2) / (1 + ρ ^ 2) = 1 - 2 * fraction ρ := by
    unfold fraction
    field_simp
    ring
  have hs : (2 * ρ / (1 + ρ ^ 2)) = 2 * (ρ / (1 + ρ ^ 2)) := by ring
  rw [postV, scatter, hc, hs, smul_add ‖v - w‖, smul_comm ‖v - w‖,
    NormedSpace.norm_smul_normalize]
  unfold amplitude
  module

private theorem postW_eq (x v w ω : Vel) (τ ρ : ℝ) :
    x + τ • postW v w (scatter (NormedSpace.normalize (v - w)) ρ ω) =
      (1 - fraction ρ) • (x + τ • w) + fraction ρ • (x + τ • v) +
        (-amplitude τ ρ v w) • ω := by
  have hp := postV_eq x v w ω τ ρ
  have hs := collision_momentum v w (scatter (NormedSpace.normalize (v - w)) ρ ω)
  rw [eq_sub_of_add_eq' hs]
  calc
    _ = (x + τ • v) + (x + τ • w) -
        (x + τ • postV v w (scatter (NormedSpace.normalize (v - w)) ρ ω)) := by module
    _ = _ := by rw [hp]; module

private theorem mix_norm_sq (u y ω : Vel) (a d : ℝ)
    (hω : ‖ω‖ = 1) (hinner : ⟪u, ω⟫ = ⟪y, ω⟫) (hd : d ^ 2 = a * (1 - a) * ‖u - y‖ ^ 2) :
    bracket ((1 - a) • u + a • y + d • ω) ^ 2 =
      mix a (bracket u ^ 2) (bracket y ^ 2) + 2 * d * ⟪y, ω⟫ := by
  simp only [bracket_sq, mix, norm_add_sq_real, real_inner_smul_right, real_inner_smul_left,
    inner_add_left, hinner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hω, hd, norm_sub_sq_real]
  ring

/-- The two transverse perturbations are opposite and the deterministic
parts are convex combinations of the incoming squared brackets. -/
theorem gauge_post_sq (x v w ω : Vel) (τ ρ : ℝ) (hω : ‖ω‖ = 1) (hperp : ⟪v - w, ω⟫ = 0) :
    gauge x τ (postV v w (scatter (NormedSpace.normalize (v - w)) ρ ω)) ^ 2 =
      mix (fraction ρ) (gauge x τ v ^ 2) (gauge x τ w ^ 2) + fluctuation x v w τ ρ ω ∧
    gauge x τ (postW v w (scatter (NormedSpace.normalize (v - w)) ρ ω)) ^ 2 =
      mix (fraction ρ) (gauge x τ w ^ 2) (gauge x τ v ^ 2) - fluctuation x v w τ ρ ω := by
  have hi : ⟪x + τ • v, ω⟫ = ⟪x + τ • w, ω⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left, add_sub_add_left_eq_sub, ← smul_sub,
      real_inner_smul_left, hperp, mul_zero]
  have hd := amplitude_sq x v w τ ρ
  unfold gauge fluctuation
  rw [postV_eq, postW_eq, mix_norm_sq _ _ _ _ _ hω hi hd,
    mix_norm_sq _ _ _ _ _ hω hi.symm (by rw [neg_sq, norm_sub_rev, hd]), hi]
  exact ⟨rfl, by ring⟩

/-- The azimuthal fluctuation has a square bounded by a multiple of
the product of the two squared brackets. -/
theorem fluctuation_sq (x v w ω : Vel) (τ ρ : ℝ) (hω : ‖ω‖ = 1)
    (hvw : gauge x τ w ≤ gauge x τ v) :
    fluctuation x v w τ ρ ω ^ 2 ≤
      16 * fraction ρ * (1 - fraction ρ) * gauge x τ v ^ 2 * gauge x τ w ^ 2 := by
  obtain ⟨ha, ha', _⟩ := fraction_bounds ρ
  have haa := sub_nonneg.mpr ha'
  have hu : ‖x + τ • v - (x + τ • w)‖ ≤ 2 * gauge x τ v := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_bracket _)
      ((norm_le_bracket _).trans hvw))
  have hi : |⟪x + τ • w, ω⟫| ≤ gauge x τ w := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [hω, mul_one]
    exact norm_le_bracket _
  have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hi'
  rw [fluctuation, mul_pow, mul_pow, amplitude_sq]
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (mul_nonneg ha haa)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hu' (sq_nonneg 2)) hi' (sq_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- Exact conservation of the squared gauges on the azimuthal support. -/
theorem gauge_post_sum (x v w ω : Vel) (τ ρ : ℝ)
    (hω : ‖ω‖ = 1) (hperp : ⟪v - w, ω⟫ = 0) :
    gauge x τ (postV v w (scatter (NormedSpace.normalize (v - w)) ρ ω)) ^ 2 +
        gauge x τ (postW v w (scatter (NormedSpace.normalize (v - w)) ρ ω)) ^ 2 =
      gauge x τ v ^ 2 + gauge x τ w ^ 2 := by
  obtain ⟨hv, hw⟩ := gauge_post_sq x v w ω τ ρ hω hperp
  rw [hv, hw, add_add_sub_cancel, mix_sum]

end Boltzmann.Povzner
