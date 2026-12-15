module

public import BoltzmannBlowup.Torus.Regularity.CarlemanSmooth

/-!
# Assembly of the derivative tail estimate of the distant gain (§3.2, `eq:dergain`)

The cutoff `carlemanEta`, measurability of the integrand `carlemanPhi` in
`ω = (ũ, s)`, and a crude bound of `carlemanBnd` on each dyadic piece, used to
differentiate under the integral sign piece by piece.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### The phase cutoff -/

/-- The smooth phase cutoff `χ(2R² - |x|² - |v|²)`. -/
def carlemanEta (R : ℝ) (z : Vel × Vel) : ℝ :=
  Real.smoothTransition (2 * R ^ 2 - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

/-- The cutoff is smooth. -/
theorem carlemanEta_contDiff (R : ℝ) : ContDiff ℝ 8 (carlemanEta R) := by
  unfold carlemanEta
  have hs : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  exact hs.comp (contDiff_const.sub (((contDiff_norm_sq ℝ).comp contDiff_fst).add
    ((contDiff_norm_sq ℝ).comp contDiff_snd)))

/-- The cutoff equals one on `|x|² + |v|² ≤ 2R² - 1`. -/
theorem carlemanEta_one {R : ℝ} {z : Vel × Vel} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 2 * R ^ 2 - 1) :
    carlemanEta R z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `|z|² ≤ |x|² + |v|²`. -/
private theorem carleman_q_ge (z : Vel × Vel) : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖z.2‖]

/-- `|x|² + |v|² ≤ 2|z|²`. -/
theorem carleman_q_le (z : Vel × Vel) : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

/-- The cutoff vanishes for `|z| > 2R`. -/
theorem carlemanEta_zero {R : ℝ} (hR : 0 ≤ R) {z : Vel × Vel} (hz : 2 * R < ‖z‖) :
    carlemanEta R z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := carleman_q_ge z
  nlinarith

/-- Global jet bounds of the cutoff. -/
theorem carlemanEta_jet {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, carlemanJet (carlemanEta R) z C 1 := by
  obtain ⟨C, hC, hb⟩ := carleman_bound_compact isOpen_univ (carlemanEta_contDiff R).contDiffOn
    (isCompact_closedBall (0 : Vel × Vel) (2 * R)) (subset_univ _)
  refine ⟨C, hC, fun z i hi => ?_⟩
  rw [one_pow, mul_one]
  by_cases hz : ‖z‖ ≤ 2 * R
  · exact hb i hi z (mem_closedBall_zero_iff.mpr hz)
  · push Not at hz
    have hev : carlemanEta R =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun y hy => carlemanEta_zero hR hy
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hC
    · rw [iteratedFDeriv_const_of_ne hi0.ne']; simpa using hC

/-! ### Measurability -/

/-- The rotation is jointly measurable. -/
private theorem carlemanRot_measurable :
    Measurable (fun q : Vel × Vel × Vel => carlemanRot q.1 q.2.1 q.2.2) := by
  unfold carlemanRot; fun_prop

/-- `g₂` is measurable. -/
private theorem carlemanG2_measurable : Measurable carlemanG2 := by
  unfold carlemanG2
  exact ((carlemanEv_contDiff.continuous.norm).measurable.mul carlemanG1_continuous.measurable).inv

/-- `g₃` is measurable. -/
private theorem carlemanG3_measurable : Measurable carlemanG3 := by
  unfold carlemanG3
  refine carlemanTheta_contDiff.continuous.measurable.comp ?_
  have h1 := carlemanEv_contDiff.continuous.measurable
  fun_prop

/-- `g₄` is measurable. -/
private theorem carlemanG4_measurable : Measurable carlemanG4 := by
  unfold carlemanG4
  have h1 := carlemanEv_contDiff.continuous.measurable
  have h2 : Measurable (fun p : carlemanV3 => carlemanN (carlemanEv p)) := carlemanN_measurable.comp h1
  exact carlemanRot_measurable.comp (measurable_fst.prodMk (h2.prodMk
    (measurable_fst.comp measurable_snd)))

/-- `carlemanY0` is measurable. -/
private theorem carlemanY0_measurable : Measurable carlemanY0 := by
  unfold carlemanY0
  have h1 : Measurable (fun ω : Vel × carlemanE0 => carlemanN ω.1) := carlemanN_measurable.comp measurable_fst
  have h2 : Measurable (fun ω : Vel × carlemanE0 => (ω.2 : Vel)) :=
    measurable_subtype_coe.comp measurable_snd
  exact carlemanRot_measurable.comp (measurable_const.prodMk (h1.prodMk h2))

/-- The admissibility condition is measurable. -/
private theorem carlemanCond_measurable (lam0 : ℝ) : MeasurableSet {ω : Vel × carlemanE0 | carlemanCond lam0 ω.1} := by
  have h1 : Measurable (fun ω : Vel × carlemanE0 => ‖ω.1‖) := by fun_prop
  have h2 : Measurable (fun ω : Vel × carlemanE0 => ⟪carlemanN ω.1, carlemanE3⟫) := by
    have h3 : Measurable (fun ω : Vel × carlemanE0 => carlemanN ω.1) :=
      carlemanN_measurable.comp measurable_fst
    fun_prop
  exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt measurable_const h2)

/-- The integrand is measurable in `ω`. -/
theorem carlemanPhi_measurable {g : Gas} {t : ℝ}
    (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) (n m : ℕ) (η : Vel × Vel → ℝ)
    (lam0 : ℝ) (z : Vel × Vel) : Measurable (fun ω => carlemanPhi g t n m η lam0 z ω) := by
  classical
  have hG := hc.continuous.measurable
  have hA : Measurable (fun q : Vel × Vel => carlemanLp (τ t) q.1 z + carlemanP0 q.1 q.2) := by
    have e : (fun q : Vel × Vel => carlemanLp (τ t) q.1 z + carlemanP0 q.1 q.2) =
        fun q => (carlemanN q.1, ‖q.1‖⁻¹ • q.2, ‖q.1‖⁻¹ • ((τ t)⁻¹ • z.1 + z.2)) :=
      funext fun q => carlemanLp_apply _ _ _ _
    rw [e]
    have h3 : Measurable (fun q : Vel × Vel => carlemanN q.1) := carlemanN_measurable.comp measurable_fst
    have h5 : Measurable (fun q : Vel × Vel => ‖q.1‖⁻¹) := measurable_fst.norm.inv
    exact h3.prodMk ((h5.smul measurable_snd).prodMk (h5.smul measurable_const))
  have h1 := carlemanG1_continuous.measurable.comp hA
  have h2 := carlemanG2_measurable.comp hA
  have h3 := carlemanG3_measurable.comp hA
  have h4 := carlemanG4_measurable.comp hA
  have hst := Real.smoothTransition.continuous.measurable
  have hF : Measurable (fun q : Vel × Vel => carlemanPhiF g t n m η q.1 q.2 z) := by
    unfold carlemanPhiF
    have hf1 : Measurable (fun q : Vel × Vel => g t z.1 (q.1 - (τ t)⁻¹ • z.1)) :=
      hG.comp (measurable_const.prodMk (measurable_fst.sub measurable_const))
    have hf2 : Measurable (fun q : Vel × Vel => g t z.1 (z.2 + ‖q.1‖ •
        carlemanG4 (carlemanLp (τ t) q.1 z + carlemanP0 q.1 q.2))) :=
      hG.comp (measurable_const.prodMk (measurable_const.add
        ((measurable_fst.norm).smul h4)))
    have hp1 : Measurable (fun q : Vel × Vel => Real.smoothTransition (2 - ‖q.1‖ / ((m : ℝ) + 1) *
        carlemanG1 (carlemanLp (τ t) q.1 z + carlemanP0 q.1 q.2))) :=
      hst.comp (measurable_const.sub ((measurable_fst.norm.div_const _).mul h1))
    have hp2 : Measurable (fun q : Vel × Vel => Real.smoothTransition (2 - ‖q.1‖ / ((n : ℝ) + 1) *
        carlemanG1 (carlemanLp (τ t) q.1 z + carlemanP0 q.1 q.2))) :=
      hst.comp (measurable_const.sub ((measurable_fst.norm.div_const _).mul h1))
    have hJ : Measurable (fun q : Vel × Vel => 2 / (Real.pi * ‖q.1‖ ^ 2) *
        carlemanG2 (carlemanLp (τ t) q.1 z + carlemanP0 q.1 q.2)) :=
      (measurable_const.div (measurable_const.mul (measurable_fst.norm.pow_const 2))).mul h2
    exact ((((measurable_const.mul hJ).mul h3).mul (hp1.sub hp2)).mul hf1).mul hf2
  have hY : Measurable (fun ω : Vel × carlemanE0 => ((ω.1, carlemanY0 ω) : Vel × Vel)) :=
    measurable_fst.prodMk carlemanY0_measurable
  have hF' := hF.comp hY
  simp only [Function.comp_def] at hF'
  unfold carlemanPhi
  exact Measurable.ite (carlemanCond_measurable lam0) hF' measurable_const

end BoltzmannBlowup.Torus
