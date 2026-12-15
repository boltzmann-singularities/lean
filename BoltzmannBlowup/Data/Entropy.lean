module

public import BoltzmannBlowup.Data.Moments
public import BoltzmannBlowup.Singularity.Density

/-!
# Absolute entropy in §2.3

A pointwise upper bound and integrability against P₀ control both signs
of the entropy on phase space. We apply this directly to the initial
datum, with the same implication available for each later time slice.

§2.3, Theorem 1 (`theo:main`). Main declarations `entropy_lower`,
`entropy_integrable_of_moments` and `initial_integrals`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannBlowup

/-- The negative entropy density is dominated by a quadratic moment
and an integrable reference Gaussian. The estimate also covers zero. -/
theorem entropy_lower {r : ℝ} (hr : 0 ≤ r) (A : ℝ) :
    -(A * r + Real.exp (-A)) ≤ r * Real.log r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_add, zero_mul]
    exact neg_nonpos.mpr (Real.exp_pos _).le
  have he := Real.exp_pos (-A)
  have hl := Real.log_le_sub_one_of_pos (div_pos he h)
  rw [Real.log_div he.ne' h.ne', Real.log_exp] at hl
  have hz := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul (Real.exp (-A) / r), div_mul_cancel₀ _ h.ne'] at hz
  linarith only [hz, h]

/-- For a bounded nonnegative gas, joint second moments imply finite
absolute entropy. This applies independently of the evolution law. -/
theorem entropy_integrable_of_moments {g : Vel × Vel → ℝ} {M : ℝ}
    (hm : Measurable g) (hn : ∀ z, 0 ≤ g z) (hu : ∀ z, g z ≤ M)
    (hi : Integrable (fun z : Vel × Vel => (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * g z)
      (volume.prod volume)) :
    Integrable (fun z => g z * Real.log (g z)) (volume.prod volume) := by
  have hG : Integrable (fun x : Vel => Real.exp (-(‖x‖ ^ 2))) := by
    simpa only [sub_zero, one_smul] using integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have hmeas : Measurable (fun z => g z * Real.log (g z)) := by fun_prop
  refine ((hi.const_mul (M + 1)).add (hG.mul_prod hG)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hV : bracket z.2 ^ 2 = 1 + ‖z.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  change ‖g z * Real.log (g z)‖ ≤
    (M + 1) * ((bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * g z) +
      Real.exp (-(‖z.1‖ ^ 2)) * Real.exp (-(‖z.2‖ ^ 2))
  rw [Real.norm_eq_abs, ← Real.exp_add, ← neg_add, hV, abs_le]
  have hM := (hn z).trans (hu z)
  have hX := mul_nonneg (sq_nonneg ‖z.1‖) (hn z)
  have hY := mul_nonneg (sq_nonneg ‖z.2‖) (hn z)
  have hP := mul_nonneg hM (add_nonneg (hn z) (add_nonneg hX hY))
  constructor
  · linarith only [hP, hn z, entropy_lower (hn z) (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)]
  · have h₁ := mul_le_mul_of_nonneg_left ((Real.log_le_self (hn z)).trans (hu z)) (hn z)
    have h₂ := mul_nonneg hM (add_nonneg hX hY)
    linarith only [h₁, h₂, hX, hY, hn z, Real.exp_pos (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))]

/-- The integrated density, kinetic energy, spatial second moment and
absolute entropy of the initial data in Theorem 1 are all finite. -/
theorem initial_integrals (k : Kernel) {d : ℝ} (hd : 0 < d) :
    let f := fun z : Vel × Vel => datum k d z.1 z.2
    Integrable f (volume.prod volume) ∧
      Integrable (fun z => ‖z.2‖ ^ 2 * f z) (volume.prod volume) ∧
      Integrable (fun z => ‖z.1‖ ^ 2 * f z) (volume.prod volume) ∧
      Integrable (fun z => f z * Real.log (f z)) (volume.prod volume) := by
  intro f
  have hi := initial_moments_integrable k hd
  have hm : Measurable f := by unfold f datum profile width bracket; fun_prop
  have hn (z : Vel × Vel) : 0 ≤ f z := (datum_pos hd k _ _).le
  have hu (z : Vel × Vel) : f z ≤ d := by
    have hV : 1 ≤ bracket z.2 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖z.2‖])
    have hdeg : 0 ≤ degree k := by unfold degree; linarith [k.nonneg]
    have hB : profile k z.2 ≤ 1 :=
      (hard_profile_le k z.2).trans (one_div_le_one_div_of_le zero_lt_one
        (Real.one_le_rpow hV hdeg) |>.trans (by norm_num))
    exact (mul_le_of_le_one_right (mul_nonneg hd.le (profile_pos k z.2).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (by positivity : 0 ≤ 1 + width k z.2 ^ 2) (sq_nonneg ‖z.1 + z.2‖))))).trans
      (mul_le_of_le_one_right hd.le hB)
  have hV (z : Vel × Vel) : bracket z.2 ^ 2 = 1 + ‖z.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_),
    hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_),
    hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_),
    entropy_integrable_of_moments hm hn hu hi⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    exact le_mul_of_one_le_left (hn z) (by linarith [hV z, sq_nonneg ‖z.2‖, sq_nonneg ‖z.1‖])
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn z))]
    exact mul_le_mul_of_nonneg_right (by linarith [hV z, sq_nonneg ‖z.1‖]) (hn z)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn z))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (hn z)

end BoltzmannBlowup
