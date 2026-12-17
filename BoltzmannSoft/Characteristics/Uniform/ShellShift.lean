module

public import BoltzmannSoft.Characteristics.Uniform.Ball

/-!
# Common bound for the translated shell average

For §2.1, `eq:shift` (2.3), `shell_shift_integral` is the uniform volume
average over R ≤ |u| < 2R. It applies at every positive scale R
and even to shift fractions greater than one. The two cases are
separated according to whether the shell can approach the translated
origin. The coefficient A in the volume A Rⁿ is supplied
by either the three-dimensional calculation or Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Set

namespace BoltzmannSoft.Uniform

open Parameters

variable {n : ℕ}

/-- Half-open shell in the variable u = v−w. -/
def shell (n : ℕ) (R : ℝ) : Set (Vel n) := {u | ‖u‖ ∈ Ico R (2 * R)}

/-- Borel measurability of a shell. -/
theorem shell_measurable (n : ℕ) (R : ℝ) : MeasurableSet (shell n R) :=
  measurableSet_Ico.preimage measurable_norm

/-- Finite volume of a velocity shell. -/
theorem shell_finite (n : ℕ) (R : ℝ) : volume (shell n R) ≠ ⊤ := by
  have h : shell n R ⊆ ball (0 : Vel n) (2 * R) := by
    intro y hy
    rw [mem_ball, dist_zero_right]
    exact hy.2
  exact (lt_of_le_of_lt (measure_mono h) measure_ball_lt_top).ne

private theorem shell_far (k : Parameters n) (v : Vel n) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (h : 4 * (c * R) ≤ bracket v) {u : Vel n} (hu : u ∈ shell n R) :
    profile k (v - c • u) ≤ 256 * scalarProfile k (bracket v + c * R) := by
  have hv := bracket_pos v
  have hb := bracket_triangle v (c • u)
  rw [norm_smul, Real.norm_of_nonneg hc] at hb
  apply scalarProfile_four k (by positivity)
  have hl := mul_le_mul_of_nonneg_left hu.2.le hc
  linarith only [hb, h, hl, hv]

variable [NeZero n]

private theorem shell_near (k : Parameters n) (v : Vel n) {R c : ℝ} (hR : 0 < R)
    {A : ℝ} (hA : 0 < A) (hvol : volume.real (shell n R) = A * R ^ n)
    (hc : 0 < c) (h : bracket v ≤ 4 * (c * R)) :
    (∫ u in shell n R, profile k (v - c • u)) ≤
      10 ^ n * ballCost n (degree k) / A *
        scalarProfile k (bracket v + c * R) * volume.real (shell n R) := by
  let M := bracket v + c * R
  have hv := bracket_pos v
  have hM : 0 < M := by unfold M; positivity
  have hM' : 2 * M ≤ 10 * c * R := by unfold M; linarith only [h]
  have hB := ballCost_pos k
  have hs := scalarProfile_pos k hM
  have hy (u : Vel n) (hu : u ∈ shell n R) : v - c • u ∈ ball (0 : Vel n) (2 * M) := by
    rw [mem_ball, dist_zero_right]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    unfold M
    linarith only [norm_le_bracket v, hv, mul_lt_mul_of_pos_left hu.2 hc]
  let F := (ball (0 : Vel n) (2 * M)).indicator (profile k)
  obtain ⟨hi, hb⟩ := profile_ball_integral k (show 0 < 2 * M by positivity)
  have hF : Integrable F := hi.integrable_indicator measurableSet_ball
  have hT : Integrable (fun u : Vel n => F (v - c • u)) :=
    (hF.comp_sub_left v).comp_smul hc.ne'
  have hn (u : Vel n) : 0 ≤ F (v - c • u) :=
    indicator_nonneg (fun y _ => (profile_pos k y).le) _
  calc
    _ = ∫ u in shell n R, F (v - c • u) := by
      refine setIntegral_congr_fun (shell_measurable n R) fun u hu => ?_
      exact (indicator_of_mem (hy u hu) _).symm
    _ ≤ ∫ u, F (v - c • u) := setIntegral_le_integral hT (ae_of_all _ hn)
    _ = (c ^ n)⁻¹ * ∫ y in ball (0 : Vel n) (2 * M), profile k y := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun y => F (v - y)) c (hR := hc.le),
        integral_sub_left_eq_self F volume v, show Module.finrank ℝ (Vel n) = n by simp [Vel],
        smul_eq_mul, show (∫ y, F y) = _ from integral_indicator measurableSet_ball]
    _ ≤ (c ^ n)⁻¹ * (ballCost n (degree k) * (10 * c * R) ^ n * scalarProfile k M) := by
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
      have hsm := scalarProfile_antitone k hM (show M ≤ 2 * M by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hM' n) hB.le) hsm
        (scalarProfile_pos k (by positivity)).le (by positivity)
    _ = _ := by
      rw [hvol, mul_pow, mul_pow]
      unfold M
      field_simp

/-- Unnormalised form of (2.3) on the shell. -/
theorem shell_shift_integral (k : Parameters n) (v : Vel n) {R c : ℝ} (hR : 0 < R)
    {A : ℝ} (hA : 0 < A) (hvol : volume.real (shell n R) = A * R ^ n) (hc : 0 ≤ c) :
    IntegrableOn (fun u : Vel n => profile k (v - c • u)) (shell n R) ∧
    (∫ u in shell n R, profile k (v - c • u)) ≤ (256 + 10 ^ n * ballCost n (degree k) / A) *
      scalarProfile k (bracket v + c * R) * volume.real (shell n R) := by
  have h₁ : IntegrableOn (fun _ : Vel n => (1 : ℝ)) (shell n R) := integrableOn_const (shell_finite n R)
  have hm : Measurable (fun u : Vel n => profile k (v - c • u)) :=
    (profile_measurable k).comp (by fun_prop)
  have hi : IntegrableOn (fun u : Vel n => profile k (v - c • u)) (shell n R) := by
    refine h₁.mono' hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (profile_pos k _)]
    exact profile_le_one k _
  have hv := bracket_pos v
  have hs := scalarProfile_pos k (show 0 < bracket v + c * R by positivity)
  have hV : 0 < volume.real (shell n R) := hvol.symm ▸ (by positivity : 0 < A * R ^ n)
  have hB := ballCost_pos k
  refine ⟨hi, ?_⟩
  rcases le_or_gt (4 * (c * R)) (bracket v) with h | h
  · have hcst : IntegrableOn (fun _ : Vel n => 256 * scalarProfile k (bracket v + c * R))
        (shell n R) := integrableOn_const (shell_finite n R)
    refine (setIntegral_mono_on hi hcst (shell_measurable n R) fun _ hu =>
      shell_far k v hR hc h hu).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hs.le) hV.le
  · have hcp : 0 < c := hc.lt_of_ne (by rintro rfl; linarith)
    exact (shell_near k v hR hA hvol hcp h.le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num)) hs.le) hV.le)

end BoltzmannSoft.Uniform
