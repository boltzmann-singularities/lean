module

public import BoltzmannSoft.Plane.Characteristics.ShellLaw
public import BoltzmannSoft.Plane.Characteristics.Pair

/-!
# Gain and loss averages on a planar annulus

Section 2.1, `eq:shell` (2.2). The theorem `shell_estimate` bounds
the two normalised expectations with the exact profile B(V+R).
The constant depends only on the exponent p. The proof works at
every positive scale, in particular at all the dyadic scales of
the manuscript. It uses the joint law from `ShellLaw` and the
shift bound `shell_shift` of (2.3).
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannSoft.Plane.LineEstimate

/-- The product of the two outgoing profiles as a function of (w,σ). -/
def outgoingProduct (k : Kernel) (v : Vel) (z : CollisionSpace) : ℝ :=
  profile k (postV v z.1 z.2.val) * profile k (postW v z.1 z.2.val)

private theorem shell_pair (k : Kernel) (v w y z : Vel) {R : ℝ} (hR : 0 < R)
    (hu : R ≤ ‖v - w‖) (he : ‖y‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) :
    profile k y * profile k z ≤
      256 * scalarProfile k (bracket v + R) * (profile k y + profile k z) := by
  have hM := add_pos (bracket_pos v) hR
  have hs := scalarProfile_pos k hM
  have hh (a b : Vel) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2)
      (h' : bracket b ≤ bracket a) : profile k a ≤ 256 * scalarProfile k (bracket v + R) := by
    have hl := larger_bracket h h'
    apply scalarProfile_four k hM
    linarith only [(max_le_iff.mp hl).1, (max_le_iff.mp hl).2, hu]
  rcases le_total (bracket z) (bracket y) with h | h
  · exact mul_le_mul (hh y z he h) (le_add_of_nonneg_left (profile_pos k y).le)
      (profile_pos k z).le (by positivity)
  · rw [mul_comm (profile k y) (profile k z)]
    exact mul_le_mul (hh z y ((add_comm _ _).trans he) h)
      (le_add_of_nonneg_right (profile_pos k z).le) (profile_pos k y).le (by positivity)

private theorem shell_gain_pointwise (k : Kernel) (v : Vel) {R : ℝ} (hR : 0 < R)
    (z : CollisionSpace) :
    shellTerm k v R (outgoingProduct k v) z ≤
      256 * scalarProfile k (bracket v + R) *
        (shellTerm k v R (fun y => profile k (v - displacement (-1) (v - y.1) y.2)) z +
          shellTerm k v R (fun y => profile k (v - displacement 1 (v - y.1) y.2)) z) := by
  by_cases hu : ‖v - z.1‖ ∈ Ico R (2 * R)
  · have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
    have h := shell_pair k v z.1 _ _ hR hu.1 (collision_energy v z.1 z.2.val hσ)
    simp only [shellTerm, shellIndicator, indicator_of_mem hu, one_mul, outgoingProduct,
      displacement_v, displacement_w]
    rw [← mul_add, mul_left_comm (256 * scalarProfile k _)]
    exact mul_le_mul_of_nonneg_left h (angularWeight_nonneg k _ _)
  · simp only [shellTerm, shellIndicator, indicator_of_notMem hu, zero_mul, mul_zero, add_zero,
      le_refl]

/-- The loss expectation in (2.2) is the shift bound with c = 1. -/
theorem shell_loss (k : Kernel) (v : Vel) {R : ℝ} (hR : 0 < R) :
    Integrable (shellTerm k v R (fun z => profile k z.1)) collisionMeasure ∧
    shellAverage k v R (fun z => profile k z.1) ≤
      shellShiftCost (degree k) * scalarProfile k (bracket v + R) := by
  obtain ⟨hi, h⟩ := shell_shift k v hR zero_le_one
  simp only [one_smul, one_mul] at hi h
  have hm : Measurable (fun u : Vel => profile k (v - u)) :=
    (profile_contDiff k).continuous.measurable.comp (measurable_const.sub measurable_id)
  obtain ⟨hI, hE⟩ := shellAverage_single k v R hm hi
  simp only [sub_sub_cancel] at hI hE
  exact ⟨hI, hE.trans_le h⟩

/-- The gain expectation in (2.2). The incoming B(V) is recovered
by averaging the slower profile under the joint angular law. -/
theorem shell_gain (k : Kernel) (v : Vel) {R : ℝ} (hR : 0 < R) :
    Integrable (shellTerm k v R (outgoingProduct k v)) collisionMeasure ∧
    shellAverage k v R (outgoingProduct k v) / profile k v ≤
      512 * shellShiftCost (degree k) * scalarProfile k (bracket v + R) := by
  let G := shellTerm k v R (outgoingProduct k v)
  let C := 256 * scalarProfile k (bracket v + R)
  have hC : 0 < C := mul_pos (by norm_num) (scalarProfile_pos k (add_pos (bracket_pos v) hR))
  obtain ⟨h₁, b₁⟩ := shell_displacement k v hR (by norm_num : |(-1 : ℝ)| ≤ 1)
  obtain ⟨h₂, b₂⟩ := shell_displacement k v hR (by norm_num : |(1 : ℝ)| ≤ 1)
  have hi := (h₁.add h₂).const_mul C
  have hm : Measurable G := by
    refine shellTerm_measurable k v R ?_
    unfold outgoingProduct profile bracket postV postW
    fun_prop
  have hn (z : CollisionSpace) : 0 ≤ G z := mul_nonneg (angularWeight_nonneg k _ _)
    (mul_nonneg (shellIndicator_nonneg R _) (mul_nonneg (profile_pos k _).le (profile_pos k _).le))
  have hG : Integrable G collisionMeasure := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    exact shell_gain_pointwise k v hR z
  refine ⟨hG, ?_⟩
  unfold shellAverage
  rw [div_le_iff₀ (profile_pos k v), div_le_iff₀ (shell_volume_pos hR)]
  refine (integral_mono hG hi (shell_gain_pointwise k v hR)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add h₁ h₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) hC.le).trans_eq ?_
  unfold C
  ring

/-- Equation (2.2). The same bound works for all normalised cutoffs
and all positive radii, with no dependence on the time horizon. -/
theorem shell_estimate (k : Kernel) (v : Vel) {R : ℝ} (hR : 0 < R) :
    shellAverage k v R (fun z => profile k z.1) +
      shellAverage k v R (outgoingProduct k v) / profile k v ≤
        513 * shellShiftCost (degree k) * scalarProfile k (bracket v + R) := by
  exact (add_le_add (shell_loss k v hR).2 (shell_gain k v hR).2).trans_eq (by ring)

end BoltzmannSoft.Plane.LineEstimate
