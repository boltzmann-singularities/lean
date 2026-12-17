module

public import Boltzmann.Data.Transport
public import Boltzmann.Data.Statements

/-!
# Phase moments and density bounds

In §5 after `eq:uniform` (4.6), moments of order 2+ξ are controlled whenever ξ <
p−5. The key estimate is `phase_power_mul_W_le`. The shear in `integral_W` makes
the bound independent of time. We include the local mass and energy densities
claimed immediately after Theorem 1 (`theo:main`).

The resulting estimates are `phase_moments_of_W`, `mass_energy_density_of_W` and
`quadratic_moment_of_W`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set

/-- The joint phase weight occurring in the compactness argument. -/
def phaseRadius (z : Vel × Vel) : ℝ := 1 + ‖z.1‖ + ‖z.2‖

/-- The joint radius is bounded below by one. -/
theorem one_le_phaseRadius (z : Vel × Vel) : 1 ≤ phaseRadius z := by
  unfold phaseRadius
  linarith only [norm_nonneg z.1, norm_nonneg z.2]

/-- The elementary spatial estimate used in §5. -/
theorem norm_x_le_H_add_V {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    ‖x‖ ≤ H t x v + bracket v := by
  have h := norm_sub_le (Y t x v) ((1 - t) • v)
  have he : Y t x v - (1 - t) • v = x := add_sub_cancel_right _ _
  rw [he, norm_smul, Real.norm_eq_abs] at h
  have ht' : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  exact h.trans (add_le_add (norm_le_bracket _) ((mul_le_of_le_one_left (norm_nonneg _) ht').trans
    (norm_le_bracket _)))

/-- The product of the spatial and velocity brackets dominates the full radius. -/
theorem phaseRadius_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    phaseRadius (x, v) ≤ 4 * (bracket v * H t x v) := by
  have hv := one_le_bracket v
  have hh : 1 ≤ H t x v := one_le_bracket _
  have hvh := le_mul_of_one_le_right (bracket_pos v).le hh
  have hhv := le_mul_of_one_le_left (zero_le_one.trans hh) hv
  change 1 + ‖x‖ + ‖v‖ ≤ _
  linarith only [hv, hvh, hhv, norm_x_le_H_add_V ht x v, norm_le_bracket v]

/-- Multiplication by the joint bth phase moment costs at most b powers
of each bracket. This allows real orders just above two. -/
theorem phase_power_mul_W_le (p : ℝ) {b t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Icc (0 : ℝ) 2)
    (x v : Vel) :
    phaseRadius (x, v) ^ b * W p t x v ≤ 4 ^ b * W (p - b) t x v := by
  have hV := bracket_pos v
  have hH : 0 < H t x v := bracket_pos _
  have hr := zero_le_one.trans (one_le_phaseRadius (x, v))
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr (phaseRadius_le ht x v) hb)
    (W_pos _ _ _ _).le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hV.le hH.le,
    W, W, show -(p - b) = b + -p by ring,
    show -m (p - b) = b + -m p by unfold m; ring, Real.rpow_add hV, Real.rpow_add hH]
  ring

/-- The weight integral at exponent p, independent of the transport time. -/
def weightMass (p : ℝ) : ℝ :=
  (∫ x : Vel, bracket x ^ (-m p)) * ∫ v : Vel, bracket v ^ (-p)

/-- The weight mass is nonnegative. -/
theorem weightMass_nonneg (p : ℝ) : 0 ≤ weightMass p := by
  change 0 ≤ (∫ x : Vel, bracket x ^ (-m p)) * ∫ v : Vel, bracket v ^ (-p)
  rw [← integral_W p 0]
  exact integral_nonneg fun z => (W_pos _ _ _ _).le

/-- A general uniform L¹ bound for functions controlled by the transported weight. -/
theorem integrable_le_of_W {p A : ℝ} (hp : 3 < p) (t : ℝ) {g : Vel × Vel → ℝ}
    (hg : Measurable g) (hb : ∀ x v, |g (x, v)| ≤ A * W p t x v) :
    Integrable g ∧ (∫ z, |g z|) ≤ A * weightMass p := by
  have hi := (integrable_W hp t).const_mul A
  have hgi := hi.mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb z.1 z.2))
  refine ⟨hgi, (integral_mono hgi.abs hi (fun z => hb z.1 z.2)).trans_eq ?_⟩
  rw [integral_const_mul, integral_W]
  rfl

/-- Uniform phase moments in §5, including all orders b in [0,p−3). -/
theorem phase_moments_of_W {p A b t : ℝ} (hb : 0 ≤ b) (hp : b + 3 < p)
    (hA : 0 ≤ A) (ht : t ∈ Icc (0 : ℝ) 2) {g : Vel × Vel → ℝ}
    (hg : Measurable g) (hW : ∀ x v, |g (x, v)| ≤ A * W p t x v) :
    Integrable (fun z => phaseRadius z ^ b * g z) ∧
    (∫ z, |phaseRadius z ^ b * g z|) ≤ A * 4 ^ b * weightMass (p - b) := by
  refine integrable_le_of_W (show 3 < p - b by linarith) t
    (by unfold phaseRadius; fun_prop) ?_
  intro x v
  have hr := zero_le_one.trans (one_le_phaseRadius (x, v))
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr _), mul_assoc A]
  refine (mul_le_mul_of_nonneg_left (hW x v) (Real.rpow_nonneg hr _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (phase_power_mul_W_le p hb ht x v) hA

/-- A uniform pointwise bound by the polynomial velocity tail. -/
theorem W_le_tail {p : ℝ} (hp : 0 ≤ p) (t : ℝ) (x v : Vel) :
    W p t x v ≤ bracket v ^ (-p) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos v).le _)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (show -m p ≤ 0 by unfold m; linarith))

/-- Local velocity moments are bounded uniformly in time and position. -/
theorem density_bound_of_W {p A : ℝ} (n : ℕ) (hp : (n : ℝ) + 3 < p)
    (hA : 0 ≤ A) (t : ℝ) (x : Vel) {g : Vel → ℝ}
    (hg : Measurable g) (hW : ∀ v, |g v| ≤ A * W p t x v) :
    Integrable (fun v => ‖v‖ ^ n * g v) ∧
    (∫ v, |‖v‖ ^ n * g v|) ≤ A * ∫ v : Vel, ‖v‖ ^ n * bracket v ^ (-p) := by
  have hp0 : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi := ((integrable_moment_bracket_rpow_neg_iff n p).mpr hp).const_mul A
  have hle (v : Vel) : |‖v‖ ^ n * g v| ≤ A * (‖v‖ ^ n * bracket v ^ (-p)) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg v) n), mul_left_comm A]
    exact mul_le_mul_of_nonneg_left ((hW v).trans
      (mul_le_mul_of_nonneg_left (W_le_tail hp0 t x v) hA)) (by positivity)
  have hgi : Integrable (fun v => ‖v‖ ^ n * g v) := hi.mono' (by fun_prop)
    (Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (hle v))
  exact ⟨hgi, (integral_mono hgi.abs hi hle).trans_eq (integral_const_mul _ _)⟩

/-- Bounded mass and energy densities for nonnegative profiles satisfying the envelope. -/
theorem mass_energy_density_of_W {p A : ℝ} (hp : 5 < p)
    (hA : 0 ≤ A) (t : ℝ) (x : Vel) {g : Vel → ℝ}
    (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (hW : ∀ v, g v ≤ A * W p t x v) :
    Integrable g ∧ Integrable (fun v => ‖v‖ ^ 2 * g v) ∧
    (∫ v, g v) ≤ A * (∫ v : Vel, bracket v ^ (-p)) ∧
    (∫ v, ‖v‖ ^ 2 * g v) ≤ A * ∫ v : Vel, ‖v‖ ^ 2 * bracket v ^ (-p) := by
  have hw (v : Vel) : |g v| ≤ A * W p t x v := (abs_of_nonneg (hg0 v)).trans_le (hW v)
  have h0 := density_bound_of_W 0 (show ((0 : ℕ) : ℝ) + 3 < p by simp; linarith) hA t x hg hw
  have h2 := density_bound_of_W 2 (show ((2 : ℕ) : ℝ) + 3 < p by push_cast; linarith) hA t x hg hw
  simp only [pow_zero, one_mul, abs_of_nonneg (hg0 _)] at h0
  simp only [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 _))] at h2
  exact ⟨h0.1, h2.1, h0.2, h2.2⟩

/-- The sum of the two quadratic weights, with a constant for the mass. -/
def quadraticWeight (z : Vel × Vel) : ℝ := 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- The quadratic weight includes the mass. -/
theorem one_le_quadraticWeight (z : Vel × Vel) : 1 ≤ quadraticWeight z := by
  unfold quadraticWeight
  linarith only [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

/-- Comparison with the joint weight in the moment estimate. -/
theorem quadraticWeight_le (z : Vel × Vel) : quadraticWeight z ≤ phaseRadius z ^ 2 := by
  unfold quadraticWeight phaseRadius
  nlinarith only [norm_nonneg z.1, norm_nonneg z.2, mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]

/-- All observables dominated by the joint quadratic weight are integrable
against profiles bounded by the envelope, with a uniform integral estimate. -/
theorem quadratic_moment_of_W {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {g ψ : Vel × Vel → ℝ} (hg : Measurable g)
    (hW : ∀ x v, |g (x, v)| ≤ A * W p t x v) (hψ : Measurable ψ)
    (hB : ∀ z, |ψ z| ≤ quadraticWeight z) :
    Integrable (fun z => ψ z * g z) ∧
    (∫ z, |ψ z * g z|) ≤ A * 16 * weightMass (p - 2) := by
  have hm := phase_moments_of_W (show (0 : ℝ) ≤ 2 by norm_num)
    (show (2 : ℝ) + 3 < p by linarith) hA ht hg hW
  norm_num only [Real.rpow_ofNat, show (4 : ℝ) ^ 2 = 16 by norm_num] at hm
  have hle (z : Vel × Vel) : |ψ z * g z| ≤ |phaseRadius z ^ 2 * g z| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (phaseRadius z))]
    exact mul_le_mul_of_nonneg_right ((hB z).trans (quadraticWeight_le z)) (abs_nonneg _)
  have hi : Integrable (fun z => ψ z * g z) := hm.1.abs.mono' (by fun_prop)
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hle z))
  exact ⟨hi, (integral_mono hi.abs hm.1.abs hle).trans hm.2⟩

end Boltzmann
