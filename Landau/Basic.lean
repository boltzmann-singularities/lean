module

public import Landau.Conventions

/-!
# Order and continuity of the profile

Elementary bounds used throughout (1.2)–(1.3) (`eq:data`, `eq:profile`) and
in the weights of §2 (`eq:weight`). The radial functions are controlled
on the half-lines on which the logarithms and reciprocals have the
required signs. In particular `free_pos` allows cancellation in (1.3).
-/

@[expose] public section
noncomputable section

namespace Landau

open Set

/-- The squared bracket recovers one plus the squared norm. -/
theorem bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The Japanese bracket is positive at every point. -/
theorem bracket_pos (v : Vel) : 0 < bracket v := by
  unfold bracket
  positivity

/-- The minimum of the bracket is one. -/
theorem one_le_bracket (v : Vel) : 1 ≤ bracket v := by
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The bracket dominates the norm. -/
theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v := by
  nlinarith [bracket_sq v, bracket_pos v]

/-- The bracket grows at most linearly. -/
theorem bracket_le_one_add_norm (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  nlinarith [bracket_sq v, norm_nonneg v]

/-- The bracket at the focus. -/
@[simp] theorem bracket_zero : bracket 0 = 1 := by simp [bracket]

/-- The bracket is even. -/
@[simp] theorem bracket_neg (v : Vel) : bracket (-v) = bracket v := by simp [bracket]

/-- Continuity of the bracket. -/
@[fun_prop] theorem continuous_bracket : Continuous bracket := by
  unfold bracket
  fun_prop

/-- The logarithmic factor is at least one on nonnegative radii. -/
theorem one_le_L {r : ℝ} (hr : 0 ≤ r) : 1 ≤ L r := by
  simpa only [Real.log_exp, L] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hr)

/-- Positivity of the logarithmic factor. -/
theorem L_pos {r : ℝ} (hr : 0 ≤ r) : 0 < L r := zero_lt_one.trans_le (one_le_L hr)

/-- The logarithmic factor increases with radius. -/
theorem L_strictMonoOn : StrictMonoOn L (Ici 0) := by
  intro x hx y _ h
  exact Real.log_lt_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hx)
    (add_lt_add_right h _)

/-- Continuity of L on nonnegative radii. -/
theorem L_continuousOn : ContinuousOn L (Ici 0) := by
  refine (continuousOn_const.add continuousOn_id).log ?_
  exact fun _ hr => (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hr).ne'

/-- Strict positivity of the radial amplitude off zero. -/
theorem B_pos {r : ℝ} (hr : 0 < r) : 0 < B r := by
  have := L_pos hr.le
  unfold B
  positivity

/-- The amplitude decays strictly with radius. -/
theorem B_strictAntiOn : StrictAntiOn B (Ioi 0) := by
  intro x hx y hy h
  have hx' : 0 < x := hx
  have hL := L_pos hx'.le
  apply one_div_lt_one_div_of_lt (by positivity)
  exact mul_lt_mul_of_pos_of_nonneg' (pow_lt_pow_left₀ h hx'.le (by decide))
    (Real.rpow_le_rpow hL.le (L_strictMonoOn hx'.le (le_trans hx'.le h.le) h).le
      (by norm_num)) (by positivity) (by positivity)

/-- The amplitude never exceeds one at a bracket radius. -/
theorem B_le_one {r : ℝ} (hr : 1 ≤ r) : B r ≤ 1 := by
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hr) (Real.one_le_rpow (one_le_L (zero_le_one.trans hr)) (by norm_num)))

/-- Continuity of B off zero. -/
theorem B_continuousOn : ContinuousOn B (Ioi 0) := by
  have hL := L_continuousOn.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
  refine continuousOn_const.div ((continuousOn_id.pow 2).mul
    (hL.rpow_const (fun _ _ => Or.inr (by norm_num)))) ?_
  intro r hr
  have hr' : 0 < r := hr
  have := L_pos hr'.le
  change r ^ 2 * L r ^ (3 / 4 : ℝ) ≠ 0
  positivity

/-- Strict positivity of the reciprocal width. -/
theorem D_pos {r : ℝ} (hr : 0 < r) : 0 < D r :=
  mul_pos hr (Real.rpow_pos_of_pos (L_pos hr.le) _)

/-- The reciprocal width dominates its input. -/
theorem le_D {r : ℝ} (hr : 0 ≤ r) : r ≤ D r :=
  le_mul_of_one_le_right hr (Real.one_le_rpow (one_le_L hr) (by norm_num))

/-- The reciprocal width at a bracket radius is at least one. -/
theorem one_le_D {r : ℝ} (hr : 1 ≤ r) : 1 ≤ D r :=
  hr.trans (le_D (zero_le_one.trans hr))

/-- Larger radii give strictly stronger localisation. -/
theorem D_strictMonoOn : StrictMonoOn D (Ici 0) := by
  intro x hx y hy h
  have hL := L_pos hx
  exact mul_lt_mul_of_pos_of_nonneg' h
    (Real.rpow_le_rpow hL.le (L_strictMonoOn hx hy h).le (by norm_num))
    (by positivity) hy

/-- Continuity of the reciprocal width. -/
theorem D_continuousOn : ContinuousOn D (Ici 0) :=
  continuousOn_id.mul (L_continuousOn.rpow_const (fun _ _ => Or.inr (by norm_num)))

/-- The algebraic localisation is strictly positive. -/
theorem Phi_pos (y : Vel) : 0 < Phi y := by unfold Phi; positivity

/-- The algebraic localisation is at most one. -/
theorem Phi_le_one (y : Vel) : Phi y ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg ‖y‖)))

/-- Normalisation of Φ. -/
@[simp] theorem Phi_zero : Phi 0 = 1 := by simp [Phi]

/-- Continuity of the algebraic localisation. -/
@[fun_prop] theorem continuous_Phi : Continuous Phi := by
  unfold Phi
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

/-- Positivity of the exact unit-amplitude profile. -/
theorem P_pos (y v : Vel) : 0 < P y v :=
  mul_pos (mul_pos (B_pos (bracket_pos v)) (Phi_pos _)) (Real.exp_pos _)

/-- Dropping both localisations leaves only the radial amplitude. -/
theorem P_le_B (y v : Vel) : P y v ≤ B (bracket v) := by
  refine (mul_le_of_le_one_right (mul_pos (B_pos (bracket_pos v)) (Phi_pos _)).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket y)))).trans ?_
  exact mul_le_of_le_one_right (B_pos (bracket_pos v)).le (Phi_le_one _)

/-- The maximum in the spatial variable occurs at y = 0. -/
@[simp] theorem P_zero_left (v : Vel) : P 0 v = B (bracket v) := by simp [P]

/-- The profile is jointly continuous in the two vectors. -/
theorem continuous_P : Continuous (fun z : Phase => P z.1 z.2) := by
  have h := continuous_bracket.comp (continuous_snd (X := Vel))
  have hB := B_continuousOn.comp_continuous h (fun z => bracket_pos z.2)
  have hD := D_continuousOn.comp_continuous h (fun z => (bracket_pos z.2).le)
  exact (hB.mul (continuous_Phi.comp (hD.smul continuous_fst))).mul
    (Real.continuous_exp.comp (continuous_const.sub (continuous_bracket.comp continuous_fst)))

/-- All free profiles with positive amplitude are strictly positive. -/
theorem free_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) (x v : Vel) : 0 < free ε t x v :=
  mul_pos hε (P_pos _ _)

/-- The free profile agrees with the datum at time zero. -/
@[simp] theorem free_zero (ε : ℝ) (x v : Vel) : free ε 0 x v = datum ε x v := by
  simp [free, datum]

/-- The weight ζ is strictly positive. -/
theorem zeta_pos (y v : Vel) : 0 < zeta y v :=
  div_pos (D_pos (bracket_pos _)) (bracket_pos _)

/-- The derivative cost is at least one at nonnegative remaining time. -/
theorem one_le_lam {s : ℝ} (hs : 0 ≤ s) (y v : Vel) : 1 ≤ lam s y v :=
  le_add_of_nonneg_right (mul_nonneg hs (zeta_pos y v).le)

/-- The commuted weights can always be divided out before focusing. -/
theorem weight_pos (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (y v : Vel) : 0 < weight j s y v :=
  mul_pos (P_pos y v) (pow_pos (zero_lt_one.trans_le (one_le_lam hs y v)) _)

end Landau
