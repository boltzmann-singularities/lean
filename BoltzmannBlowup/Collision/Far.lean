module

public import BoltzmannBlowup.Characteristics.InstantGain
public import BoltzmannBlowup.Data.Analytic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The gain when both outgoing velocities carry a large bracket

For the velocity weights discussed in the last paragraph of Remark 3
(`rem:schwartz`), order the outgoing brackets U ≥ Z and assume V ≤ 10n Z,
where V is the bracket of the incoming velocity v. In this region of (1.1)
(`eq:boltzmann`), the gain admits a bound using the weight of order 2n at
the first outgoing velocity and the critical weight of order p at the second.
Energy conservation leaves four powers of decay on the scale V. The
resulting partner integral is independent of v.

Main declarations `farVelocityMajorant`, `far_gain_pointwise` and
`far_velocity_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup

/-- The numerical coefficient for a velocity weight of order 2n. -/
def farVelocityConstant (n : ℕ) : ℝ := 2 ^ (2 * n + 1) * (10 * n : ℝ) ^ 4

/-- The rescaled fourth-order tail. Its integral in w is constant in v. -/
def farVelocityMajorant (n : ℕ) (v w : Vel) : ℝ :=
  farVelocityConstant n / (bracket v ^ 3 * bracket ((bracket v)⁻¹ • w) ^ 4)

/-- Nonnegativity of the partner bound. -/
theorem farVelocityMajorant_nonneg (n : ℕ) (v w : Vel) :
    0 ≤ farVelocityMajorant n v w := by
  have hv := bracket_pos v
  unfold farVelocityMajorant farVelocityConstant
  positivity

private theorem farVelocityMajorant_eq (n : ℕ) (v w : Vel) :
    farVelocityMajorant n v w =
      farVelocityConstant n / bracket v ^ 3 * (1 / bracket ((bracket v)⁻¹ • w) ^ 4) := by
  rw [div_mul_div_comm, mul_one, farVelocityMajorant]

/-- The partner integral is absolutely convergent. -/
theorem farVelocityMajorant_integrable (n : ℕ) (v : Vel) :
    Integrable (farVelocityMajorant n v) := by
  have hi := (integrable_comp_smul_iff volume _ (inv_ne_zero (bracket_pos v).ne')).mpr
    fourth_tail_integrable
  exact (hi.const_mul (farVelocityConstant n / bracket v ^ 3)).congr
    (ae_of_all _ fun w => (farVelocityMajorant_eq n v w).symm)

/-- The Jacobian of w ↦ w/V cancels the inverse third power. -/
theorem farVelocityMajorant_integral (n : ℕ) (v : Vel) :
    (∫ w, farVelocityMajorant n v w) =
      farVelocityConstant n * ∫ w : Vel, 1 / bracket w ^ 4 := by
  have hv := bracket_pos v
  simp_rw [farVelocityMajorant_eq]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun w : Vel => 1 / bracket w ^ 4) _ (hR := (inv_pos.mpr hv).le),
    show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul, inv_pow, inv_inv]
  field_simp

private theorem far_scaled_sq (v w : Vel) :
    (bracket v * bracket ((bracket v)⁻¹ • w)) ^ 2 = bracket v ^ 2 + ‖w‖ ^ 2 := by
  have hv := bracket_pos v
  rw [mul_pow, bracket_sq ((bracket v)⁻¹ • w), norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hv).le, mul_add, mul_one, ← mul_pow,
    ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]

private theorem far_energy {v w u z : Vel}
    (he : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2)
    (hz : bracket z ≤ bracket u) :
    bracket v ≤ 2 * bracket u ∧ ‖v - w‖ ≤ 4 * bracket u ∧
      bracket v * bracket ((bracket v)⁻¹ • w) ≤ 2 * bracket u := by
  have hu : 0 ≤ 2 * bracket u := mul_nonneg (by norm_num) (bracket_pos u).le
  have hs : bracket v ^ 2 + ‖w‖ ^ 2 ≤ (2 * bracket u) ^ 2 := by
    linarith only [he, bracket_sq u, bracket_sq z, bracket_sq v, sq_nonneg (bracket u),
      pow_le_pow_left₀ (bracket_pos z).le hz 2]
  have hv := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg ‖w‖)).trans hs) hu
  have hw := le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg (bracket v))).trans hs) hu
  have hv' : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  exact ⟨hv, (norm_sub_le v w).trans (by linarith only [hv, hv', hw]),
    le_of_sq_le_sq ((far_scaled_sq v w).trans_le hs) hu⟩

private theorem far_speed (k : Kernel) {V U r : ℝ} (hv : 0 < V) (hr : 0 ≤ r)
    (hv' : V ≤ 2 * U) (hr' : r ≤ 4 * U) :
    r ^ k.γ * V ^ 4 ≤ 4 * U * V ^ degree k := by
  have ha : 1 ≤ 4 * U / V := (one_le_div hv).mpr (by linarith only [hv', hv])
  have h := Real.rpow_le_rpow_of_exponent_le ha k.le_one
  rw [Real.rpow_one] at h
  have hl := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv.le k.γ)
  rw [← Real.mul_rpow (zero_le_one.trans ha) hv.le, div_mul_cancel₀ _ hv.ne'] at hl
  refine (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow hr hr' k.nonneg).trans hl) (pow_nonneg hv.le 4)).trans_eq ?_
  rw [degree, Real.rpow_add hv, Real.rpow_ofNat]
  field_simp

private theorem far_critical_weight (k : Kernel) {V N Z : ℝ} (hv : 0 < V) (hz : 0 < Z)
    (hn : 1 ≤ N) (hfar : V ≤ N * Z) :
    V ^ degree k ≤ N ^ 4 * Z ^ degree k := by
  have hp : 0 ≤ degree k := by unfold degree; linarith only [k.nonneg]
  have hp' : degree k ≤ 4 := by unfold degree; linarith only [k.le_one]
  refine (Real.rpow_le_rpow hv.le hfar hp).trans ?_
  rw [Real.mul_rpow (zero_le_one.trans hn) hz.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hn hp').trans_eq (Real.rpow_ofNat _ _))
    (Real.rpow_nonneg hz.le _)

private theorem far_weights (k : Kernel) (n : ℕ) (hn : 256 ≤ n) {V U Z r S : ℝ}
    (hv : 0 < V) (hu : 0 < U) (hz : 0 < Z) (hr : 0 ≤ r) (hs : 0 < S)
    (hv' : V ≤ 2 * U) (hr' : r ≤ 4 * U) (hs' : V * S ≤ 2 * U)
    (hfar : V ≤ (10 * n : ℝ) * Z) :
    V ^ (2 * n) * r ^ k.γ * (V ^ 3 * S ^ 4) ≤
      U ^ (2 * n) * Z ^ degree k * farVelocityConstant n := by
  have hn' : (1 : ℝ) ≤ 10 * n := by
    have h : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h]
  have hspeed := (far_speed k hv hr hv' hr').trans
    (mul_le_mul_of_nonneg_left (far_critical_weight k hv hz hn' hfar) (by positivity))
  let m := 2 * n - 5
  have he : 2 * n = m + 5 := (Nat.sub_add_cancel (by omega)).symm
  calc
    _ = (r ^ k.γ * V ^ 4) * (V * S) ^ 4 * V ^ m := by rw [he, pow_add]; ring
    _ ≤ (4 * U * ((10 * n : ℝ) ^ 4 * Z ^ degree k)) * (2 * U) ^ 4 * (2 * U) ^ m :=
      mul_le_mul (mul_le_mul hspeed (pow_le_pow_left₀ (by positivity) hs' 4)
        (by positivity) (by positivity)) (pow_le_pow_left₀ hv.le hv' m)
          (by positivity) (by positivity)
    _ = _ := by
      rw [farVelocityConstant, he]
      simp only [mul_pow, pow_add]
      ring

/-- In the region V ≤ 10n Z, an order 2n bound on the larger outgoing
velocity and a critical bound on the smaller one control the weighted gain. -/
theorem far_gain_pointwise (k : Kernel) (n : ℕ) (hn : 256 ≤ n) {f : Vel → ℝ} {A B : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hA : ∀ z, bracket z ^ (2 * n) * f z ≤ A)
    (hB : ∀ z, bracket z ^ degree k * f z ≤ B) (v w u z : Vel)
    (he : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2)
    (hz : bracket z ≤ bracket u) (hfar : bracket v ≤ (10 * n : ℝ) * bracket z) :
    bracket v ^ (2 * n) * (‖v - w‖ ^ k.γ * f u * f z) ≤ A * B * farVelocityMajorant n v w := by
  obtain ⟨hv', hr', hs'⟩ := far_energy he hz
  have hv := bracket_pos v
  have hu := bracket_pos u
  have hz' := bracket_pos z
  have hs := bracket_pos ((bracket v)⁻¹ • w)
  have hw := far_weights k n hn hv hu hz' (norm_nonneg (v - w)) hs hv' hr' hs' hfar
  have ha : 0 ≤ A := (mul_nonneg (pow_nonneg hu.le _) (hf u)).trans (hA u)
  have h := mul_le_mul (hA u) (hB z)
    (mul_nonneg (Real.rpow_nonneg hz'.le _) (hf z)) ha
  rw [farVelocityMajorant, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = (bracket v ^ (2 * n) * ‖v - w‖ ^ k.γ *
        (bracket v ^ 3 * bracket ((bracket v)⁻¹ • w) ^ 4)) * (f u * f z) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hw (mul_nonneg (hf u) (hf z))).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h
        (show 0 ≤ farVelocityConstant n by unfold farVelocityConstant; positivity)))

/-- A partner majorant in the far region for the propagation of high
velocity weights in Remark 3, with uniformly bounded integral. -/
theorem far_velocity_bound (k : Kernel) (n : ℕ) (hn : 256 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : Vel → Vel → ℝ,
      (∀ v, Integrable (D v)) ∧ (∀ v w, 0 ≤ D v w) ∧ (∀ v, (∫ w, D v w) ≤ C) ∧
      ∀ (f : Vel → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B → (∀ z, 0 ≤ f z) →
        (∀ z, bracket z ^ (2 * n) * f z ≤ A) →
        (∀ z, bracket z ^ degree k * f z ≤ B) →
        ∀ (v w u z : Vel), ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 →
          bracket z ≤ bracket u → bracket v ≤ (10 * n : ℝ) * bracket z →
          bracket v ^ (2 * n) * (‖v - w‖ ^ k.γ * f u * f z) ≤ A * B * D v w := by
  refine ⟨farVelocityConstant n * ∫ w : Vel, 1 / bracket w ^ 4, ?_,
    farVelocityMajorant n, farVelocityMajorant_integrable n, farVelocityMajorant_nonneg n,
    fun v => (farVelocityMajorant_integral n v).le,
    fun _ _ _ _ _ => far_gain_pointwise k n hn⟩
  exact mul_nonneg (by unfold farVelocityConstant; positivity)
    (integral_nonneg fun _ => by positivity)

end BoltzmannBlowup
