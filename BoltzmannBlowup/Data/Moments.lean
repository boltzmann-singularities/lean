module

public import BoltzmannBlowup.Data.IntegralTest
public import BoltzmannBlowup.Singularity.Envelope
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mass and both second moments of (1.2)

The coordinate change in §2.1 is implemented by translating and dilating
each spatial slice separately. The factor D(V)⁻³ multiplies the velocity
density. The remaining spatial Gaussian absorbs the quadratic weight.

§2.1, `eq:datum` (1.2). Main declarations `scaled_gaussian_integrable`,
`initial_moment_bound` and `initial_moments_integrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannBlowup

/-- Strict positivity of the spatial concentration parameter. -/
theorem width_pos (k : Kernel) (v : Vel) : 0 < width k v := by
  have hb : 0 < bracket v := by unfold bracket; positivity
  have hl : 0 < Real.log (Real.exp 1 + bracket v) :=
    Real.log_pos (by linarith only [Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1), hb])
  unfold width
  positivity

/-- Integrability after the spatial change of variables y = D(V)(x + S v).
Here F may include additional velocity weights. -/
theorem shifted_scaled_gaussian_integrable (k : Kernel) (S : Vel → Vel)
    (hS : Measurable S) {F : Vel → ℝ}
    (hm : Measurable F) (hn : ∀ v, 0 ≤ F v)
    (hi : Integrable fun v => F v * width k v ^ (-3 : ℤ)) :
    Integrable (fun z : Vel × Vel =>
      F z.2 * Real.exp (-(‖width k z.2 • (z.1 + S z.2)‖ ^ 2))) (volume.prod volume) := by
  let G := fun x : Vel => Real.exp (-(‖x‖ ^ 2))
  have hG : Integrable G := by
    simpa only [G, sub_zero, one_smul] using
      integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have hmeas : Measurable (fun z : Vel × Vel => F z.2 * G (width k z.2 • (z.1 + S z.2))) := by
    unfold G width bracket
    fun_prop
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine Eventually.of_forall fun v => ?_
    have hs := (integrable_comp_smul_iff volume G (width_pos k v).ne').2 hG
    exact (hs.comp_add_right (S v)).const_mul (F v)
  · have he (v : Vel) :
        (∫ x : Vel, ‖F v * G (width k v • (x + S v))‖) =
          F v * width k v ^ (-3 : ℤ) * ∫ x, G x := by
      have hpos (x : Vel) : 0 ≤ F v * G (width k v • (x + S v)) :=
        mul_nonneg (hn v) (Real.exp_pos _).le
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
      rw [integral_const_mul,
        integral_add_right_eq_self (fun x : Vel => G (width k v • x)) (S v),
        Measure.integral_comp_smul volume G,
        show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (width_pos k v).le _)),
        show width k v ^ (-3 : ℤ) = (width k v ^ 3)⁻¹ by norm_num, mul_assoc]
    exact (hi.mul_const (∫ x, G x)).congr (Eventually.of_forall fun v => (he v).symm)

/-- Integrability after the spatial change of variables y = D(V)(x + v).
Here F may include additional velocity weights. -/
theorem scaled_gaussian_integrable (k : Kernel) {F : Vel → ℝ}
    (hm : Measurable F) (hn : ∀ v, 0 ≤ F v)
    (hi : Integrable fun v => F v * width k v ^ (-3 : ℤ)) :
    Integrable (fun z : Vel × Vel =>
      F z.2 * Real.exp (-(‖width k z.2 • (z.1 + z.2)‖ ^ 2))) (volume.prod volume) :=
  shifted_scaled_gaussian_integrable k id measurable_id hm hn hi

/-- The weight P₀ of §2.3 can be absorbed by the broad Gaussian.
Only the narrower Gaussian with scale D(V) is left to integrate. -/
theorem initial_moment_bound (k : Kernel) {d : ℝ} (hd : 0 < d) (x v : Vel) :
    (bracket v ^ 2 + ‖x‖ ^ 2) * datum k d x v ≤
      (5 * d * (bracket v ^ 2 * profile k v)) *
        Real.exp (-(‖width k v • (x + v)‖ ^ 2)) := by
  have hV : bracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have htri : ‖x‖ ≤ ‖x + v‖ + ‖v‖ := by
    simpa using norm_sub_le (x + v) v
  have hsq := pow_le_pow_left₀ (norm_nonneg x) htri 2
  have h₁ : bracket v ^ 2 + ‖x‖ ^ 2 ≤ 3 * bracket v ^ 2 + 2 * ‖x + v‖ ^ 2 := by
    nlinarith only [hV, hsq, sq_nonneg (‖x + v‖ - ‖v‖)]
  have h₂ : (bracket v ^ 2 + ‖x‖ ^ 2) * Real.exp (-(‖x + v‖ ^ 2)) ≤
      5 * bracket v ^ 2 := by
    have hexp : Real.exp (-(‖x + v‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hpoly : ‖x + v‖ ^ 2 * Real.exp (-(‖x + v‖ ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
      linarith only [Real.add_one_le_exp (‖x + v‖ ^ 2)]
    have hq := mul_le_of_le_one_right (sq_nonneg (bracket v)) hexp
    nlinarith only [hV, sq_nonneg ‖v‖, hq, hpoly,
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(‖x + v‖ ^ 2))).le]
  have he : -((1 + width k v ^ 2) * ‖x + v‖ ^ 2) =
      -(‖x + v‖ ^ 2) + -(‖width k v • (x + v)‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [datum, he, Real.exp_add]
  have h := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (mul_pos hd (profile_pos k v)).le (Real.exp_pos (-(‖width k v • (x + v)‖ ^ 2))).le)
  linarith only [h]

/-- Joint integrability in the original (x,v) coordinates of the datum
times P₀. This is the initial term in the moment iteration of §2.3. -/
theorem initial_moments_integrable (k : Kernel) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z : Vel × Vel =>
      (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * datum k d z.1 z.2) (volume.prod volume) := by
  let F := fun v : Vel => bracket v ^ 2 * profile k v
  have hm : Measurable F := by unfold F profile bracket; fun_prop
  have hn (v : Vel) : 0 ≤ F v := mul_nonneg (sq_nonneg _) (profile_pos k v).le
  have hi := (scaled_gaussian_integrable k hm hn (energy_weight_integrable k)).const_mul (5 * d)
  have hm' : Measurable (fun z : Vel × Vel =>
      (bracket z.2 ^ 2 + ‖z.1‖ ^ 2) * datum k d z.1 z.2) := by
    unfold datum profile width bracket
    fun_prop
  refine hi.mono' hm'.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (datum_pos hd k _ _).le), ← mul_assoc]
  exact initial_moment_bound k hd z.1 z.2

end BoltzmannBlowup
