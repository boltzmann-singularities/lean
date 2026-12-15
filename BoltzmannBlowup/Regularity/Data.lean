module

public import BoltzmannBlowup.Regularity.Weights
public import BoltzmannBlowup.Data.Chain
public import BoltzmannBlowup.Collision.Product
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed phase differences of the datum

For §2.5, `eq:chain` (2.1) supplies the initial bound in the weights used
for `eq:product` (2.7). We pass to Fréchet derivative norms and then apply
the mean value theorem once for each of the phase increments.
The main results are `datum_op_norm` and `datum_diff`.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff

namespace BoltzmannBlowup.Regular

/-- The product of the increment norms is nonnegative. -/
theorem prod_nonneg (l : List Phase) : 0 ≤ (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons h l ih => simpa only [List.map_cons, List.prod_cons] using mul_nonneg (norm_nonneg h) ih

/-- Finite differences preserve smoothness. -/
theorem diff_smooth {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (l : List Phase) :
    ContDiff ℝ ∞ (diff F l) := by
  induction l with
  | nil => exact hF
  | cons h l ih => exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

/-- Control a mixed difference by the highest derivative on the ball
containing every intermediate translation. -/
theorem mixed_mvt {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (l : List Phase)
    (hl : ∀ h ∈ l, ‖h‖ ≤ 1) (z : Phase) (j : ℕ) {M : ℝ}
    (hM : ∀ w ∈ closedBall z (l.length : ℝ),
      ‖iteratedFDeriv ℝ (j + l.length) F w‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (diff F l) z‖ ≤ M * (l.map norm).prod := by
  induction l generalizing z j with
  | nil => simpa only [diff, List.length_nil, Nat.add_zero, List.map_nil, List.prod_nil, mul_one] using
             hM z (mem_closedBall_self (by simp))
  | cons h l ih =>
    have hd := diff_smooth hF l
    have hd' : ContDiff ℝ j (fun p => diff F l (p + h)) :=
      (hd.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    have hb (w : Phase) (hw : w ∈ closedBall z 1) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j (diff F l)) w‖ ≤ M * (l.map norm).prod := by
      rw [norm_fderiv_iteratedFDeriv]
      apply ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      intro y hy
      rw [show j + 1 + l.length = j + (h :: l).length by rw [List.length_cons]; omega]
      apply hM
      simp only [mem_closedBall, List.length_cons, Nat.cast_add, Nat.cast_one] at hy hw ⊢
      exact (dist_triangle y w z).trans (add_le_add hy hw)
    have hm := (convex_closedBall z (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := j) (mod_cast ENat.natCast_lt_top j) hd x)
      hb (mem_closedBall_self zero_le_one)
      (show z + h ∈ closedBall z 1 by
        simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hl h (List.mem_cons_self ..))
    change ‖iteratedFDeriv ℝ j ((fun p => diff F l (p + h)) - diff F l) z‖ ≤ _
    rw [iteratedFDeriv_sub hd' (hd.of_le (by simp)), Pi.sub_apply, iteratedFDeriv_comp_add_right]
    simp only [List.map_cons, List.prod_cons, add_sub_cancel_left] at hm ⊢
    exact hm.trans_eq (by ring)

/-- The cost `D` is bounded by a constant times a power of the phase radius. -/
theorem width_radius (k : Kernel) (z : Phase) :
    width k z.2 ≤ (Real.exp 1 + 1) * radius z ^ cost k := by
  have hr := radius_pos z
  have hb := bracket_pos z.2
  have ha : 0 ≤ widthExponent k := by linarith [(width_range k).1]
  have he : 1 ≤ Real.exp 1 + 1 := le_add_of_nonneg_left (Real.exp_pos _).le
  have h : Real.log (Real.exp 1 + bracket z.2) ≤ (Real.exp 1 + 1) * radius z := by
    have hs := Real.log_le_sub_one_of_pos (add_pos (Real.exp_pos 1) hb)
    linarith only [hs, bracket_le_radius z, mul_le_mul_of_nonneg_left (radius_one z) (Real.exp_pos 1).le]
  have h' : Real.log (Real.exp 1 + bracket z.2) ^ (1 / 24 : ℝ) ≤
      (Real.exp 1 + 1) * radius z ^ (1 / 24 : ℝ) := by
    refine (Real.rpow_le_rpow (profile_log_pos _).le h (by norm_num : (0 : ℝ) ≤ 1/24)).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans he) hr.le]
    have he' : (Real.exp 1 + 1) ^ (1/24 : ℝ) ≤ Real.exp 1 + 1 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le he (by norm_num : (1/24 : ℝ) ≤ 1)
    exact mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hr.le _)
  unfold width cost
  rw [Real.rpow_add hr, mul_left_comm (Real.exp 1 + 1)]
  exact mul_le_mul (Real.rpow_le_rpow hb.le (bracket_le_radius z) ha) h'
    (Real.rpow_nonneg (profile_log_pos _).le _) (Real.rpow_nonneg hr.le _)

/-- The finite-difference weight dominates the corresponding factor of
(2.1), with any fixed loss of Gaussian rate. -/
theorem weight_compare (k : Kernel) (j : ℕ) {c : ℝ} (hc : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Phase,
      profile k z.2 * width k z.2 ^ j * Real.exp (-‖Y z‖ ^ 2) ≤ C * Z k j c t z := by
  obtain ⟨A, hA, ha⟩ := poly_exp 3 (sub_pos.mpr hc)
  let B := Real.exp 1 + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨8 * B ^ j * A, by positivity, fun t ht z => ?_⟩
  have hr := radius_pos z
  have hb := bracket_pos z.2
  have hD : 0 ≤ width k z.2 :=
    mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (profile_log_pos _).le _)
  have hp : profile k z.2 ≤ (2 * (1 + ‖Y z‖)) ^ 3 / radius z ^ 3 := by
    refine (profile_le_cubic k z.2).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    apply pow_le_pow_left₀ hr.le
    exact (radius_le_bracket z).trans_eq (by ring)
  have hp' := mul_le_mul hp (pow_le_pow_left₀ hD (width_radius k z) j)
    (pow_nonneg hD _) (by positivity)
  have he : (1 + ‖Y z‖) ^ 3 * Real.exp (-‖Y z‖ ^ 2) ≤
      A * Real.exp (-(c - t / 4) * ‖Y z‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (ha _ (norm_nonneg _)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg ht (sq_nonneg ‖Y z‖)])) hA.le
  refine (mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le).trans ?_
  calc
    _ = (8 * B ^ j * orderWeight k j z) * ((1 + ‖Y z‖) ^ 3 * Real.exp (-‖Y z‖ ^ 2)) := by
      unfold B orderWeight
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he
      (mul_nonneg (by positivity) (orderWeight_pos k j z).le)).trans_eq (by unfold Z; ring)

/-- The operator norm of every phase derivative of the datum is bounded by the initial Gaussian weight of that order. -/
theorem datum_op_norm (k : Kernel) (d : ℝ) (j : ℕ) {c : ℝ} (hc : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum k d p.1 p.2) z‖ ≤ C * Z k j c 0 z := by
  let F := fun p : Phase => datum k d p.1 p.2
  let A := fun z => (Z k j c 0 z)⁻¹ • iteratedFDeriv ℝ j F z
  have h (u : Fin j → Phase) : ∃ C : ℝ, ∀ z : Phase, ‖A z u‖ ≤ C := by
    obtain ⟨l, hl, he⟩ := InitialChain.frechet_mixed k d u
    obtain ⟨B, hB, hb⟩ := InitialChain.datum_chain k l
    obtain ⟨M, _, hm⟩ := weight_compare k j hc
    refine ⟨B * |d| * M, fun z => ?_⟩
    have hZ := Z_pos k j c 0 z
    have hp := profile_pos k z.2
    have hd : 0 ≤ width k z.2 :=
      mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (Real.rpow_nonneg (profile_log_pos _).le _)
    unfold A F
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hZ), inv_mul_le_iff₀ hZ, Real.norm_eq_abs, congrFun he z]
    refine (hb d z).trans ?_
    rw [hl]
    have h₁ : Real.exp (-((1 + width k z.2 ^ 2 / 2) * ‖z.1 + z.2‖ ^ 2)) ≤
        Real.exp (-‖Y z‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      unfold Y
      nlinarith only [mul_nonneg (sq_nonneg (width k z.2)) (sq_nonneg ‖z.1 + z.2‖)]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    calc
      _ = (B * |d|) * (profile k z.2 * width k z.2 ^ j * Real.exp (-‖Y z‖ ^ 2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hm 0 le_rfl z) (by positivity)).trans_eq (by ring)
  obtain ⟨C, hC⟩ := InitialChain.uniform_norm (A := Phase) A h
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have hZ := Z_pos k j c 0 z
  have hs := (hC z).trans (le_max_left C 0)
  unfold A F at hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ), inv_mul_le_iff₀ hZ, mul_comm] at hs
  exact hs

/-- The order-`j` mixed difference of the datum costs the product of the
step sizes and has the corresponding weight, uniformly in the steps. -/
theorem datum_diff (k : Kernel) (d : ℝ) (j : ℕ) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : List Phase, l.length = j →
      (∀ h ∈ l, ‖h‖ ≤ 1) → ∀ z,
      |diff (fun p => datum k d p.1 p.2) l z| ≤ C * (l.map norm).prod * Z k j c t z := by
  obtain ⟨c', hlo, hhi⟩ := exists_between hc'
  obtain ⟨A, hA, ha⟩ := datum_op_norm k d j hhi
  obtain ⟨B, hB, hb⟩ := Z_shift k j (Nat.cast_nonneg j) hc hlo hhi.le
  refine ⟨A * B, by positivity, fun t ht l hl hh z => ?_⟩
  let F := fun p : Phase => datum k d p.1 p.2
  have hm (w : Phase) (hw : w ∈ closedBall z (l.length : ℝ)) :
      ‖iteratedFDeriv ℝ (0 + l.length) F w‖ ≤ A * (B * Z k j c t z) := by
    rw [zero_add, hl]
    refine (ha w).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have h₁ : ‖w - z‖ ≤ (j : ℝ) := by rwa [mem_closedBall, dist_eq_norm, hl] at hw
    have h₂ := hb 0 ⟨le_rfl, zero_le_one⟩ z (w - z) h₁
    rw [add_sub_cancel] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    unfold Z
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (orderWeight_pos k j z).le
    exact mul_le_mul_of_nonneg_right (by linarith only [ht.1]) (sq_nonneg _)
  have h := mixed_mvt (datum_smooth k d) l hh z 0 hm
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end BoltzmannBlowup.Regular
