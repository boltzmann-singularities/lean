module

public import BoltzmannSoft.Profile.Replacement
public import BoltzmannSoft.Profile.Frequency

/-!
# Reduction of the frequency to the paper's annulus

Section 2.5, proof of `eq:profile` (2.10). The outer Gaussian yields
an extra inverse power on r ≥ τ⁻², allowing an explicit O(d) bound.
`IsMildFixedPoint.annular_loss_estimate` combines both truncations,
the speed replacement and the nonlinear error. We include only the
outer boundary of the annulus, assigning radius two to the inner term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft

namespace ProfileError

/-- The region 2 < ‖w‖ ≤ τ⁻² used in the paper's radial computation. -/
def annulus (τ : ℝ) : Set Vel := {w : Vel | 2 < ‖w‖} ∩ {w | ‖w‖ ≤ (τ ^ 2)⁻¹}

/-- The free frequency on the annulus with the speed centred at zero. -/
def annularFrequency (k : Kernel) (d τ t : ℝ) (x : Vel) : ℝ :=
  ∫ w in annulus τ, speed k w * free k d t x w

/-- The linear coefficient in the combined truncation and speed error. -/
def annularConstant (k : Kernel) : ℝ :=
  2 * (∫ w in Metric.ball (0 : Vel) 4, speed k w) + 64 * ∫ w, powerTail 1 w

/-- On the distant tail the Gaussian contributes an extra factor 8/r.
The bound applies to every position of norm at most one on the slab. -/
theorem tail_gaussian_bound {τ t : ℝ} (hτ : 0 < τ) (ht : t ≤ 1 - τ / 2)
    {x w : Vel} (hx : ‖x‖ ≤ 1) (hw : (τ ^ 2)⁻¹ ≤ ‖w‖) :
    Real.exp (-‖focusY t x w‖ ^ 2) ≤ 8 / ‖w‖ := by
  have hp : 0 < τ ^ 2 := by positivity
  have hr := (inv_pos.mpr hp).trans_le hw
  have hs := (inv_le_iff_one_le_mul₀' hp).mp hw
  have hl : (τ / 2) * ‖w‖ ≤ ‖focusY t x w‖ + 1 := by
    have he := norm_sub_le (focusY t x w) x
    rw [focusY, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (show 0 ≤ 1 - t by linarith only [ht, hτ])] at he
    unfold focusY
    linarith only [he, hx, mul_le_mul_of_nonneg_right
      (show τ / 2 ≤ 1 - t by linarith only [ht]) hr.le]
  have hm : ‖w‖ ≤ 8 * Real.exp (‖focusY t x w‖ ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right hs hr.le,
      pow_le_pow_left₀ (by positivity) hl 2,
      sq_nonneg (‖focusY t x w‖ - 1), Real.add_one_le_exp (‖focusY t x w‖ ^ 2)]
  rw [Real.exp_neg, div_eq_mul_inv, le_mul_inv_iff₀ hr, inv_mul_le_iff₀ (Real.exp_pos _),
    mul_comm]
  exact hm

/-- Removing the part beyond τ⁻² after the two replacements costs O(d). -/
theorem radial_tail_cost (k : Kernel) {d τ t : ℝ} (hd : 0 < d)
    (hτ : 0 < τ) (ht : t ≤ 1 - τ / 2) {x : Vel} (hx : ‖x‖ ≤ 1) :
    |(∫ w in {w : Vel | 2 < ‖w‖}, speed k w * free k d t x w) -
      annularFrequency k d τ t x| ≤ 8 * d * ∫ w, powerTail 1 w := by
  let S := {w : Vel | 2 < ‖w‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hA : MeasurableSet (annulus τ) :=
    hS.inter (measurableSet_le measurable_norm measurable_const)
  have hT : t < 1 := by linarith only [hτ, ht]
  have hi := radial_free_integrable k hd hT.ne x
  rw [annularFrequency, ← setIntegral_sdiff hA hi.integrableOn (inter_subset_left (s := S))]
  refine integral_le_powerTail (hS.diff hA) (by positivity) ?_
  intro w hw
  have h₂ : 2 < ‖w‖ := hw.1
  have h₁ : (τ ^ 2)⁻¹ ≤ ‖w‖ := le_of_not_gt fun h => hw.2 ⟨h₂, h.le⟩
  have hG := tail_gaussian_bound hτ ht hx h₁
  have hf : free k d t x w ≤ d * (profile k w * (8 / ‖w‖)) :=
    (free_le_envelope k hd.le t x w).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hG (profile_pos k _).le) hd.le)
  rw [abs_of_nonneg (mul_nonneg (speed_nonneg ..) (show 0 ≤ free k d t x w from (datum_pos hd k _ _).le))]
  refine (mul_le_mul_of_nonneg_left hf (speed_nonneg ..)).trans ?_
  have h := speed_profile_extra k zero_lt_one (show 1 ≤ ‖w‖ by linarith only [h₂])
  rw [Real.rpow_neg_one] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8 * d))
  rw [div_eq_mul_inv]
  ring

/-- Dropping the inner ball, replacing the speed, and truncating the
distant tail in the free frequency gives an O(d) error. -/
theorem free_annular_error (k : Kernel) {d τ t : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (ht : t ≤ 1 - τ / 2) {x v : Vel} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |loss k (free k d) t x v - annularFrequency k d τ t x| ≤ annularConstant k * d := by
  let S := {w : Vel | 2 < ‖w‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hT : t < 1 := by linarith only [hτ, ht]
  let F := fun w : Vel => speed k (v - w) * free k d t x w
  let G := fun w : Vel => speed k w * free k d t x w
  have hi : Integrable F := (free_profile_control k hd).ball.loss_integrable hT.ne x v
  have h₁ : |loss k (free k d) t x v - (∫ w in S, F w)| ≤
      2 * d * ∫ u in Metric.ball (0 : Vel) 4, speed k u := by
    change |(∫ w, F w) - (∫ w in S, F w)| ≤ _
    rw [← integral_add_compl hS hi, add_sub_cancel_left, ← Real.norm_eq_abs]
    exact interior_frequency_bound (free_profile_control k hd).ball hd t x hv
  have h₂ := radial_speed_cost k hd hT.ne x hv hS (fun _ hw => le_of_lt hw)
  have h₃ := radial_tail_cost k hd hτ ht hx
  refine (abs_sub_le _ (∫ w in S, F w) _).trans (add_le_add h₁
    ((abs_sub_le _ (∫ w in S, G w) _).trans (add_le_add h₂ h₃))) |>.trans_eq ?_
  unfold annularConstant
  ring

end ProfileError

open ProfileError

/-- The two printed costs O(d²) and O(d) before logarithmic normalisation
in the proof of (2.10), uniform over the entire observing ball. -/
theorem IsMildFixedPoint.annular_loss_estimate {k : Kernel} {d τ t : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (ht : t ∈ Icc (1 - τ) (1 - τ / 2)) {x v : Vel} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |loss k f t x v - annularFrequency k d τ t x| ≤
      correctionConstant k * d ^ 2 + annularConstant k * d := by
  have hT : t < 1 := by linarith only [hτ, ht.2]
  have ht₀ : 0 ≤ t := by linarith only [hτ', ht.1]
  exact (abs_sub_le _ (loss k (free k d) t x v) _).trans (add_le_add
    (hf.loss_approximation hd ht₀ hT.ne x hv ((inTime_one k).mono hT.le))
    (free_annular_error k hd hτ ht.2 hx hv))

end BoltzmannSoft
