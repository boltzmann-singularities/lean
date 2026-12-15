module

public import BoltzmannBlowup.Fluid.Pulse.Superposition
public import BoltzmannBlowup.Fluid.Pulse.TransverseMass

/-!
# The lower bound on the central shell

In §3 after `eq:data` (3.6) the pulse is evaluated at Y = 0, in the annulus
K ≤ r|v|/ε ≤ 3K. There all three factors of the common cutoff equal
one. On each sufficiently late shell the lower estimate holds for
every partial sum that contains it, as well as for the infinite sum.
See `gate_one`, `superposition_lower` and `shell_lower`.
-/

@[expose] public section
noncomputable section

open Filter Set

namespace BoltzmannBlowup.Fluid.VelocityTail

open Pulse

variable {ε T t d : ℝ} {n m N J : ℕ} {v x : Vel} {S : Packets}

/-- The central velocity annulus of the n-th shell, in the variables of §3. -/
def Shell (ε : ℝ) (n : ℕ) (v : Vel) : Prop :=
  sc n κ ≤ sc n (-1) * ‖v‖ / ε ∧ sc n (-1) * ‖v‖ / ε ≤ 3 * sc n κ

/-- In physical variables this is the interval from Λ to 3Λ. -/
theorem shell_iff (hε : 0 < ε) :
    Shell ε n v ↔ velScale ε n ≤ ‖v‖ ∧ ‖v‖ ≤ 3 * velScale ε n := by
  have h := div_pos (sc_pos n (-1)) hε
  have he : sc n (-1) / ε * velScale ε n = sc n κ := by
    rw [velScale, ← mul_assoc, div_mul_cancel₀ _ hε.ne', sc_mul, neg_add_cancel_left]
  rw [Shell, ← div_mul_eq_mul_div, ← he, mul_left_comm (3:ℝ)]
  exact ⟨fun p => ⟨le_of_mul_le_mul_left p.1 h, le_of_mul_le_mul_left p.2 h⟩,
    fun p => ⟨mul_le_mul_of_nonneg_left p.1 h.le, mul_le_mul_of_nonneg_left p.2 h.le⟩⟩

/-- The spatial cutoffs and the velocity cutoff have a common plateau. -/
theorem gate_one (hε : 0 < ε) (hY : Y ε T t x v = 0) (hv : Shell ε n v) :
    gate n (chart ε T n t x v) = 1 := by
  have hs : ‖(chart ε T n t x v).2‖ = sc n (-1) * ‖v‖ / ε := by
    rw [chart, norm_smul_of_nonneg (div_pos (sc_pos _ _) hε).le, div_mul_eq_mul_div]
  have hr := normal_range (hv.1.trans_eq hs.symm) (hs.trans_le hv.2)
  have hc : (chart ε T n t x v).1 = 0 := by simp [chart, hY]
  have hl : longitudinal n 0 = 1 :=
    longitudinal_one (by rw [norm_zero]; exact mul_nonneg (by norm_num) (sc_nonneg _ _))
  rw [gate, hc, hl, lateral_zero, annulus_one hr.1 hr.2, one_mul]

/-- The physical speed is nondecreasing with the shell number. -/
theorem speed_mono (hε : 0 < ε) : Monotone (velScale ε) := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [velScale, velScale, sc_add]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (sc_nonneg _ _) (one_le_sc _ (by norm_num [κ]))) hε.le

/-- At sufficiently high speeds all contributing cells are nonnegative,
even when the sum starts before the admissibility threshold. -/
theorem eventually_cell_nonneg (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ v, Shell ε n v → ∀ m T t x, 0 ≤ cell ε T S d m t x v := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp S.eventually_ready
  filter_upwards [(velScale_top hε).eventually (eventually_gt_atTop (4 * velScale ε k))]
    with n hn v hv m T t x
  rcases le_total k m with h|h
  · exact (hk m h).cell_nonneg hε hd _ _ _ _
  by_contra! hneg
  have hu := ((active_of_cell hneg.ne).speed hε).2
  exact hn.not_ge (((shell_iff hε).mp hv).1.trans (hu.trans
    (mul_le_mul_of_nonneg_left (speed_mono hε h) (by norm_num))))

/-- The lower bound with the physical speed in place of the bracket. -/
theorem cell_lower (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ T t x v, Y ε T t x v = 0 → Shell ε n v →
      (velScale ε n ^ 3)⁻¹ * (sc n (-d)/2) ≤ cell ε T S d n t x v := by
  filter_upwards [eventually_core_lower S hd] with n hn T t x v hY hv
  have h := hn (chart ε T n t x v)
  rw [gate_one hε hY hv, one_mul] at h
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg (velScale_pos hε n).le _))

/-- The physical lower bound survives every upper and lower truncation
containing this shell. The threshold on n is uniform in both cutoffs. -/
theorem superposition_lower (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ N ≤ n, ∀ T t x v, Y ε T t x v = 0 → Shell ε n v →
      (velScale ε n ^ 3)⁻¹ * (sc n (-d)/2) ≤ pulse ε T S d N t x v ∧
      ∀ J, n < N+J → (velScale ε n ^ 3)⁻¹ * (sc n (-d)/2) ≤ cut ε T S d N J t x v := by
  filter_upwards [cell_lower S hε hd, eventually_cell_nonneg S hε hd]
    with n hn hp N hN T t x v hY hv
  have hcut (J : ℕ) (hJ : n < N+J) :
      (velScale ε n ^ 3)⁻¹ * (sc n (-d)/2) ≤ cut ε T S d N J t x v := by
    refine (hn T t x v hY hv).trans ?_
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
    exact Finset.single_le_sum (f := fun i => cell ε T S d (N+i) t x v)
      (fun i _ => hp v hv (N+i) T t x) (Finset.mem_range.mpr (by omega : k < J))
  refine ⟨?_,hcut⟩
  obtain ⟨J,hJ,he⟩ := ((eventually_gt_atTop n).and
    (eventually_cut_velocity hε T S d N ‖v‖)).exists
  rw [← he t x v le_rfl]
  exact hcut J (by omega)

/-- On the annulus the bracket version of the lower bound has constant 1/2. -/
theorem lower_le (hε : 0 < ε) (hv : Shell ε n v) (d : ℝ) :
    sc n (-1) ^ d / 2 * bracket v ^ (-(3:ℝ)) ≤
      (velScale ε n ^ 3)⁻¹ * (sc n (-d)/2) := by
  have hs := ((shell_iff hε).mp hv).1.trans (norm_le_bracket v)
  rw [sc_rpow, neg_one_mul, Real.rpow_neg (bracket_pos _).le, Real.rpow_ofNat, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (pow_pos (velScale_pos hε n) 3) (pow_le_pow_left₀ (velScale_pos hε n).le hs _))
    (half_pos (sc_pos _ _)).le

/-- The pointwise lower bound in §3 after (3.6), with the same constant
for the full series and for all partial sums containing the chosen index. -/
theorem shell_lower (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ N ≤ n, ∀ T t x v, Y ε T t x v = 0 → Shell ε n v →
      sc n (-1) ^ d / 2 * bracket v ^ (-(3:ℝ)) ≤ pulse ε T S d N t x v ∧
      ∀ J, n < N+J → sc n (-1) ^ d / 2 * bracket v ^ (-(3:ℝ)) ≤ cut ε T S d N J t x v := by
  filter_upwards [superposition_lower S hε hd] with n hn N hN T t x v hY hv
  obtain ⟨hp,hc⟩ := hn N hN T t x v hY hv
  exact ⟨(lower_le hε hv d).trans hp, fun J hJ => (lower_le hε hv d).trans (hc J hJ)⟩

end BoltzmannBlowup.Fluid.VelocityTail
