module

public import BoltzmannBlowup.Torus.Defs

/-!
# Scalar estimates

The time integrals `∫₀² K = 3` and `∫₀² K² = 6` of `eq:gain` (2.6), the
one-dimensional integral at zero velocity of §3.4, dyadic tail sums, and the
exponent arithmetic of §2.1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral

namespace BoltzmannBlowup.Torus

/-- `K` is nonnegative. -/
theorem K_nonneg (t : ℝ) : 0 ≤ K t :=
  Real.rpow_nonneg (abs_nonneg _) _

/-- `|u|^p` is integrable on `[0,1]` for `p > -1`. -/
private theorem abs_rpow_intervalIntegrable {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun u : ℝ => |u| ^ p) volume 0 1 := by
  refine (intervalIntegrable_rpow' hp).congr fun u hu => ?_
  rw [uIoc_of_le zero_le_one] at hu
  simp only [abs_of_pos hu.1]

/-- `∫₀¹ |u|^p = 1/(p+1)` for `p > -1`. -/
private theorem integral_abs_rpow {p : ℝ} (hp : -1 < p) :
    ∫ u in (0 : ℝ)..1, |u| ^ p = 1 / (p + 1) := by
  have h : ∫ u in (0 : ℝ)..1, |u| ^ p = ∫ u in (0 : ℝ)..1, u ^ p := by
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [abs_of_nonneg hu.1]
  rw [h, integral_rpow (Or.inl hp), Real.one_rpow,
    Real.zero_rpow (by linarith), sub_zero]

/-- The two halves of `|1-t|^p` on `[0,2]` are integrable for `p > -1`. -/
private theorem abs_one_sub_rpow_ii {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => |1 - t| ^ p) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ => |1 - t| ^ p) volume 1 2 := by
  have h := abs_rpow_intervalIntegrable hp
  constructor
  · have h1 := h.comp_sub_left 1
    simp only [sub_zero, sub_self] at h1
    exact h1.symm
  · have h2 := h.comp_sub_right 1
    norm_num only at h2
    refine h2.congr fun t _ => ?_
    simp only [abs_sub_comm]

/-- `∫₀² |1-t|^p = 2/(p+1)` for `p > -1`. -/
private theorem integral_abs_one_sub_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => |1 - t| ^ p) volume 0 2 ∧
      ∫ t in (0 : ℝ)..2, |1 - t| ^ p = 2 / (p + 1) := by
  obtain ⟨h1, h2⟩ := abs_one_sub_rpow_ii hp
  refine ⟨h1.trans h2, ?_⟩
  rw [← integral_add_adjacent_intervals h1 h2]
  have e1 : ∫ t in (0 : ℝ)..1, |1 - t| ^ p = 1 / (p + 1) := by
    rw [integral_comp_sub_left (fun u => |u| ^ p) 1]
    simp only [sub_self, sub_zero]
    exact integral_abs_rpow hp
  have e2 : ∫ t in (1 : ℝ)..2, |1 - t| ^ p = 1 / (p + 1) := by
    have : ∫ t in (1 : ℝ)..2, |1 - t| ^ p = ∫ t in (1 : ℝ)..2, |t - 1| ^ p := by
      simp only [abs_sub_comm]
    rw [this, integral_comp_sub_right (fun u => |u| ^ p) 1]
    norm_num only
    exact integral_abs_rpow hp
  rw [e1, e2]
  ring

/-- `K² = |1-t|^{-2/3}`. -/
private theorem K_sq_eq (t : ℝ) : K t ^ 2 = |1 - t| ^ (-(2 / 3 : ℝ)) := by
  unfold K
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- `∫₀² K = 3`. -/
theorem integral_K : ∫ t in (0 : ℝ)..2, K t = 3 := by
  have h := (integral_abs_one_sub_rpow (p := -(1 / 3 : ℝ)) (by norm_num)).2
  unfold K
  rw [h]
  norm_num

/-- `∫₀² K² = 6`, the time integral in `eq:gain` (2.6). -/
theorem integral_K_sq : ∫ t in (0 : ℝ)..2, K t ^ 2 = 6 := by
  have h := (integral_abs_one_sub_rpow (p := -(2 / 3 : ℝ)) (by norm_num)).2
  simp only [K_sq_eq]
  rw [h]
  norm_num

/-- `K` is integrable on `[0,2]`. -/
theorem K_integrableOn : IntegrableOn K (Icc 0 2) := by
  have h := (integral_abs_one_sub_rpow (p := -(1 / 3 : ℝ)) (by norm_num)).1
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 h

/-- `K²` is integrable on `[0,2]`. -/
theorem K_sq_integrableOn : IntegrableOn (fun t => K t ^ 2) (Icc 0 2) := by
  have h := (integral_abs_one_sub_rpow (p := -(2 / 3 : ℝ)) (by norm_num)).1
  simp only [K_sq_eq]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 h

/-- `K ≥ 1` on `[0,2]` away from the focus `t = 1` (where Lean's `0 ^ (-1/3) = 0`). -/
theorem one_le_K {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) : 1 ≤ K t := by
  have hpos : 0 < |1 - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h1))
  have hle : |1 - t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle (by norm_num)

/-- `K ≥ 2^{-1/3}` on `[0,2]` away from the focus `t = 1`. -/
private theorem K_ge_of_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) :
    (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ K t :=
  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans (one_le_K ht h1)

/-- At the focus Lean's convention `0 ^ (-1/3) = 0` gives `K 1 = 0`. -/
theorem K_one : K 1 = 0 := by
  simp [K]

/-- The antiderivative bound: `∫₀^{1/2} (1+as)^{-3/2} ≤ (5/2)/(1+a)`. -/
private theorem half_integral_le {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..(1 / 2), 1 / (1 + a * s) ^ (3 / 2 : ℝ) ≤ (5 / 2) / (1 + a) := by
  have hcont : ContinuousOn (fun s : ℝ => 1 / (1 + a * s) ^ (3 / 2 : ℝ)) (uIcc 0 (1 / 2)) := by
    refine continuousOn_const.div ((ContinuousOn.rpow_const (by fun_prop)
      fun _ _ => Or.inr (by norm_num))) fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    exact (Real.rpow_pos_of_pos (by nlinarith [hs.1]) _).ne'
  rcases le_or_gt a 4 with h4 | h4
  · have hle : ∫ s in (0 : ℝ)..(1 / 2), 1 / (1 + a * s) ^ (3 / 2 : ℝ) ≤
        ∫ s in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
      refine integral_mono_on (by norm_num) hcont.intervalIntegrable
        intervalIntegrable_const fun s hs => ?_
      have h1 : 1 ≤ (1 + a * s) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by nlinarith [hs.1]) (by norm_num)
      rw [div_le_one (by linarith)]
      exact h1
    refine hle.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    linarith
  · have ha0 : 0 < a := by linarith
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s => -(2 / a) * (1 + a * s) ^ (-(1 / 2 : ℝ))) (1 / (1 + a * s) ^ (3 / 2 : ℝ)) s := by
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      have hpos : 0 < 1 + a * s := by nlinarith [hs.1]
      have h := ((((hasDerivAt_id s).const_mul a).const_add 1).rpow_const
        (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul (-(2 / a))
      simp only [id] at h
      convert h using 1
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, Real.rpow_neg hpos.le]
      field_simp
    rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hnn : 0 ≤ (1 + a * (1 / 2)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    simp only [mul_zero, add_zero, Real.one_rpow]
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ 2 / a * (1 + a * (1 / 2)) ^ (-(1 / 2 : ℝ)) := by positivity
    have h2 : 2 / a * (1 + a) ≤ 5 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha0]; linarith
    nlinarith

/-- `2^{3/2} ≤ 3`. -/
private theorem two_rpow_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  rw [show (3 / 2 : ℝ) = 3 * (1 / 2) by norm_num, Real.rpow_mul (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  norm_num

/-- The one-dimensional integral at zero velocity of §3.4:
`∫₀¹ ds / ((1+r²s)^{3/2} (1+r²(1-s))^{3/2}) ≤ 16 (1+r²)^{-5/2}`. -/
theorem origin_integral (r : ℝ) :
    ∫ s in (0 : ℝ)..1, 1 / ((1 + r ^ 2 * s) ^ (3 / 2 : ℝ) * (1 + r ^ 2 * (1 - s)) ^ (3 / 2 : ℝ)) ≤
      16 * (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
  set a := r ^ 2 with ha_def
  have ha : 0 ≤ a := sq_nonneg r
  set g : ℝ → ℝ := fun s => 1 / ((1 + a * s) ^ (3 / 2 : ℝ) * (1 + a * (1 - s)) ^ (3 / 2 : ℝ))
    with hg_def
  have hcont : ContinuousOn g (Icc 0 1) := by
    refine continuousOn_const.div ((ContinuousOn.rpow_const (by fun_prop)
      fun _ _ => Or.inr (by norm_num)).mul (ContinuousOn.rpow_const (by fun_prop)
      fun _ _ => Or.inr (by norm_num))) fun s hs => ?_
    exact mul_ne_zero (Real.rpow_pos_of_pos (by nlinarith [hs.1]) _).ne'
      (Real.rpow_pos_of_pos (by nlinarith [hs.2]) _).ne'
  have hi1 : IntervalIntegrable g volume 0 (1 / 2) :=
    (hcont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
  have hi2 : IntervalIntegrable g volume (1 / 2) 1 :=
    (hcont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
  have hsym : ∫ s in (1 / 2 : ℝ)..1, g s = ∫ s in (0 : ℝ)..(1 / 2), g s := by
    have h := integral_comp_sub_left g 1 (a := 0) (b := 1 / 2)
    norm_num only at h
    rw [← h]
    congr 1
    funext s
    simp only [hg_def, sub_sub_cancel]
    ring_nf
  -- the bound of the second factor on `[0,1/2]`
  set c : ℝ := (2 : ℝ) ^ (3 / 2 : ℝ) / (1 + a) ^ (3 / 2 : ℝ) with hc_def
  have hpt : ∀ s ∈ Icc (0 : ℝ) (1 / 2), g s ≤ 1 / (1 + a * s) ^ (3 / 2 : ℝ) * c := by
    intro s hs
    have hX : 0 < (1 + a * s) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by nlinarith [hs.1]) _
    have hY : (1 + a) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (1 + a * (1 - s)) ^ (3 / 2 : ℝ) := by
      rw [← Real.div_rpow (by linarith) (by norm_num)]
      exact Real.rpow_le_rpow (by linarith) (by nlinarith [hs.2]) (by norm_num)
    have hP : 0 < (1 + a) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    calc g s = 1 / ((1 + a * s) ^ (3 / 2 : ℝ) * (1 + a * (1 - s)) ^ (3 / 2 : ℝ)) := rfl
      _ ≤ 1 / ((1 + a * s) ^ (3 / 2 : ℝ) * ((1 + a) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ))) :=
          one_div_le_one_div_of_le (mul_pos hX hP) (mul_le_mul_of_nonneg_left hY hX.le)
      _ = 1 / (1 + a * s) ^ (3 / 2 : ℝ) * c := by
          rw [hc_def]
          have : 0 < (1 + a) ^ (3 / 2 : ℝ) := by positivity
          field_simp
  have hXc : ContinuousOn (fun s : ℝ => 1 / (1 + a * s) ^ (3 / 2 : ℝ)) (uIcc 0 (1 / 2)) := by
    refine continuousOn_const.div ((ContinuousOn.rpow_const (by fun_prop)
      fun _ _ => Or.inr (by norm_num))) fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    exact (Real.rpow_pos_of_pos (by nlinarith [hs.1]) _).ne'
  have hhalf : ∫ s in (0 : ℝ)..(1 / 2), g s ≤
      (∫ s in (0 : ℝ)..(1 / 2), 1 / (1 + a * s) ^ (3 / 2 : ℝ)) * c := by
    rw [← intervalIntegral.integral_mul_const]
    exact integral_mono_on (by norm_num) hi1 (hXc.intervalIntegrable.mul_const c) hpt
  have hc0 : 0 ≤ c := by positivity
  have h1a : 0 < 1 + a := by linarith
  have hQ : 0 < (1 + a) ^ (3 / 2 : ℝ) := by positivity
  have hfin : (1 + a) ^ (-(5 / 2 : ℝ)) = 1 / ((1 + a) * (1 + a) ^ (3 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1a.le, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add h1a,
      Real.rpow_one, one_div]
  rw [← integral_add_adjacent_intervals hi1 hi2, hsym, hfin]
  calc (∫ s in (0 : ℝ)..(1 / 2), g s) + ∫ s in (0 : ℝ)..(1 / 2), g s
      ≤ 2 * ((5 / 2) / (1 + a) * c) := by
        have := mul_le_mul_of_nonneg_right (half_integral_le ha) hc0
        linarith
    _ = 5 * (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / ((1 + a) * (1 + a) ^ (3 / 2 : ℝ))) := by
        rw [hc_def]; field_simp
    _ ≤ 16 * (1 / ((1 + a) * (1 + a) ^ (3 / 2 : ℝ))) := by
        have : 0 ≤ 1 / ((1 + a) * (1 + a) ^ (3 / 2 : ℝ)) := by positivity
        nlinarith [two_rpow_le]

/-- Geometric tail of dyadic shells: `∑_{n} (2ⁿ R)^{-a} = R^{-a} / (1 - 2^{-a})`. -/
theorem dyadic_tail {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    HasSum (fun n : ℕ => ((2 : ℝ) ^ n * R) ^ (-a)) (R ^ (-a) / (1 - (2 : ℝ) ^ (-a))) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-a) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (R ^ (-a))
  rw [← div_eq_mul_inv] at h
  convert h using 2 with n
  rw [Real.mul_rpow (by positivity) hR.le, Real.rpow_pow_comm (by norm_num), mul_comm]

/-- The energy exponent: `q + 3β = 41/40 > 1`. -/
theorem energy_exponent : (9 / 10 : ℝ) + 3 * (1 / 24) = 41 / 40 := by norm_num

/-- The critical Sobolev exponent `s* = 15/4`: the radial integrand
`r^{2s*} B² D^{2s*-3} r²` has power `r⁻¹` and logarithm `-129/80`. -/
theorem sobolev_exponents :
    (2 : ℝ) - 6 + (2 / 3) * (2 * (15 / 4) - 3) = -1 ∧
      -2 * (9 / 10 : ℝ) + (1 / 24) * (2 * (15 / 4) - 3) = -129 / 80 := by
  constructor <;> norm_num

end BoltzmannBlowup.Torus
