module

public import BoltzmannBlowup.Regularity.Estimate

/-!
# Two-tail phase estimates

The second bound following `eq:product` (2.7) in §2.5 is used through
the ceiling of the critical Sobolev index. We prove it directly for
mixed phase differences of the nonlinear contribution in characteristic
coordinates. The estimate has six powers of velocity decay at order zero
and at least two at positive orders, sufficient for the squared norm.
The main results are `phase_difference_bound` and `regular_remainder`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannBlowup.Regular

variable {k : Kernel} {d T t : ℝ} {f : Gas}

/-- Uniformly over any family, the rough bound implies the polynomial
Gaussian estimate used to pass to derivatives. -/
theorem uniform_phase_difference_bound {ι : Type*} {G : ι → Field} {j : ℕ}
    (hg : UniformGood k T G j) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Small l → ∀ z : Phase, |diff (G i t) l z| ≤
        C * (l.map norm).prod * radius z ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
  obtain ⟨C,hC,h⟩ := hg (1/2) le_rfl (by norm_num)
  refine ⟨C,hC,fun i t ht l hn hs z => (h i t ht l hn hs z).trans ?_⟩
  have hr := radius_pos z
  have h₁ : orderWeight k j z ≤ radius z ^ j := by
    have hu : radius z ^ cost k ≤ radius z := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (radius_one z) (cost_range k).2
    refine (div_le_self (by positivity) (one_le_pow₀ (radius_one z))).trans ?_
    exact pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) hu j
  have h₂ : Real.exp (-(1 / 2 - t / 4) * ‖Y z‖ ^ 2) ≤ Real.exp (-(‖Y z‖ ^ 2) / 4) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (ht.2.trans hT.le) (sq_nonneg ‖Y z‖)]
  rw [mul_assoc (C * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity))
    (mul_nonneg hC (prod_nonneg _))

/-- All order estimates in a simpler polynomial Gaussian form. -/
theorem phase_difference_bound (hf : IsMildFixedPoint k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Small l → ∀ z : Phase, |diff (moving f t) l z| ≤
        C * (l.map norm).prod * radius z ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
  have hg : UniformGood k T (fun _ : Unit => moving f) j := by
    intro c hc hc'
    obtain ⟨C, hC, h⟩ := good_all hf hT j c hc hc'
    exact ⟨C, hC, fun _ => h⟩
  obtain ⟨C, hC, h⟩ := uniform_phase_difference_bound hg hT
  exact ⟨C, hC, h ()⟩

/-- The collision estimate after all orders have been bounded. -/
theorem collision_differences (hf : IsMildFixedPoint k d f) (hT : T < 1) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Small l → ∀ z : Phase,
      |diff (collision k (moving f) t) l z| ≤ A * (l.map norm).prod * QWeight k j (1/2) t z := by
  obtain ⟨D,hd,h⟩ := good_all hf hT j (1/2) le_rfl (by norm_num)
  obtain ⟨B,hb,hB⟩ := lower_estimate (n := j) hT (c := 1/2) le_rfl
    (by norm_num) (fun i _ => good_all hf hT i)
  obtain ⟨C,hc,hC⟩ := collision_estimate hf hT (c := 1/2) le_rfl j hb
  refine ⟨C*(D+B),by positivity,fun t ht l hn hs z => ?_⟩
  have he : Estimate k (moving f) j (1/2) 0 D t := by
    intro r hr hs' w
    rw [add_zero]
    exact h t ht r hr hs' w
  simpa only [add_zero] using hC t ht.2 (hB t ht) 0 D le_rfl hd he l hn hs z

private theorem two_tails (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊) (z : Phase) :
    (1 + ‖Y z‖) * pairWeight z * orderWeight k j z ≤
      (1 + ‖Y z‖) ^ 4 * (1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ)) := by
  have hr := radius_pos z
  have hb := bracket_pos z.2
  have hu : (radius z ^ cost k) ^ j / radius z ^ 6 ≤
      1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ) := by
    by_cases hj₀ : j = 0
    · rw [ite_eq_left hj₀,hj₀,pow_zero]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hb.le (bracket_le_radius z) 6)
    rw [ite_eq_right hj₀]
    have h₁ : (radius z ^ cost k) ^ j ≤ radius z ^ 4 := by
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_ofNat (radius z) 4]
      exact Real.rpow_le_rpow_of_exponent_le (radius_one z) (cost_sobolev k hj)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul h₁ (pow_le_pow_left₀ hb.le (bracket_le_radius z) 2)
      (by positivity) (by positivity)).trans_eq (by ring)
  calc
    _ = (1 + ‖Y z‖) ^ 4 * ((radius z ^ cost k) ^ j / radius z ^ 6) := by
      unfold pairWeight orderWeight
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

/-- Recover both algebraic tails in the difference estimates for the
nonlinear term at the orders needed for the Sobolev estimate. -/
theorem QWeight_sobolev (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, t ≤ 1 → ∀ z : Phase,
      QWeight k j (1 / 2) t z ≤ A * (1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ)) *
        Real.exp (-(‖Y z‖ ^ 2) / 8) := by
  obtain ⟨A,ha,hA⟩ := poly_exp 4 (by norm_num : (0 : ℝ) < 1/8)
  refine ⟨A,ha.le,fun t ht z => ?_⟩
  have hb := bracket_pos z.2
  have h₁ := two_tails k hj z
  have h₂ : (1 + ‖Y z‖) ^ 4 * Real.exp (-(1/2 - t/4) * ‖Y z‖ ^ 2) ≤
      A * Real.exp (-(‖Y z‖ ^ 2) / 8) := by
    refine (mul_le_mul_of_nonneg_right (hA _ (norm_nonneg _)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖Y z‖)]
  unfold QWeight Z
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm, mul_right_comm A]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

/-- The integrated nonlinear correction has the required phase difference
bounds. Only the fixed-point equation and its transported envelope enter
the proof. -/
theorem regular_remainder (_hd : 0 < d) (hf : IsMildFixedPoint k d f)
    (_hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) (j : ℕ) (hj : j ≤ ⌈sobolevIndex k⌉₊) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      (∀ h ∈ l, ‖h‖ ≤ 1) → ∀ z,
      |diff (residue k d f t) l z| ≤ C * (l.map norm).prod *
        (1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ)) * Real.exp (-(‖z.1 + z.2‖ ^ 2) / 8) := by
  obtain ⟨A,ha,hA⟩ := collision_differences hf hT j
  obtain ⟨B,hb,hB⟩ := QWeight_sobolev k hj
  refine ⟨A*B,by positivity,fun t ht l hn hs z => ?_⟩
  let C := A * B * (l.map norm).prod * (1 / bracket z.2 ^ (if j = 0 then 6 else 2 : ℕ)) *
    Real.exp (-(‖Y z‖ ^ 2) / 8)
  have h₀ := prod_nonneg l
  have hv := bracket_pos z.2
  have hC : 0 ≤ C := by unfold C; positivity
  have h (u : ℝ) (hu : u ∈ Icc 0 t) : ‖diff (collision k (moving f) u) l z‖ ≤ C := by
    have hu' : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    rw [Real.norm_eq_abs]
    exact (hA u hu' l hn hs z).trans ((mul_le_mul_of_nonneg_left
      (hB u (hu'.2.trans hT.le) z) (by positivity : 0 ≤ A * (l.map norm).prod)
      ).trans_eq (by unfold C; ring))
  rw [residue_integral hf ⟨ht.1, by linarith [ht.2]⟩, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top h).trans ?_
  rw [Real.volume_real_Icc_of_le ht.1, sub_zero]
  exact mul_le_of_le_one_right hC (ht.2.trans hT.le)

end BoltzmannBlowup.Regular
