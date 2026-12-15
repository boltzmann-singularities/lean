module

public import BoltzmannBlowup.Torus.Regularity.DistantJet
public import BoltzmannBlowup.Torus.Regularity.DistantIntegral

/-!
# The far integrand: measurability, derivative bounds, domination (§3.2, `eq:dergain`)

For the far integrand `distantPhi F G (τ t) V n y₀ w ω` in Carleman's variables:

* `distant_phi_measurable`: measurability in `ω`;
* `distant_phi_deriv_bound`: the rescaled derivatives in `w` are bounded by
  `A ∑ aF aG · distantBnd` (`distant_jet` on the region, `0` off it);
* `distant_bnd_dom`: on the ball `|w - w₀| < τ/8`, `distantBnd · D(v)^j` is dominated
  by an integrable function of `ω`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Measurability -/

private theorem distant_rot_measurable :
    Measurable (fun q : Vel × Vel × Vel => carlemanRot q.1 q.2.1 q.2.2) := by
  unfold carlemanRot; fun_prop

private theorem distant_g2_measurable : Measurable carlemanG2 := by
  unfold carlemanG2
  exact ((carlemanEv_contDiff.continuous.norm).measurable.mul distant_g1_continuous.measurable).inv

private theorem distant_g3_measurable : Measurable carlemanG3 := by
  unfold carlemanG3
  refine carlemanTheta_contDiff.continuous.measurable.comp ?_
  have h1 := carlemanEv_contDiff.continuous.measurable
  fun_prop

private theorem distant_g4_measurable : Measurable carlemanG4 := by
  unfold carlemanG4
  have h1 := carlemanEv_contDiff.continuous.measurable
  have h2 : Measurable (fun p : carlemanV3 => carlemanN (carlemanEv p)) := carlemanN_measurable.comp h1
  exact distant_rot_measurable.comp (measurable_fst.prodMk (h2.prodMk
    (measurable_fst.comp measurable_snd)))

/-- `distantCond` is a measurable condition. -/
private theorem distantCond_measurable : MeasurableSet {ω : Vel × carlemanE0 | distantCond ω.1} := by
  have h1 : Measurable (fun ω : Vel × carlemanE0 => ‖ω.1‖) := by fun_prop
  have h2 : Measurable (fun ω : Vel × carlemanE0 => ⟪carlemanN ω.1, carlemanE3⟫) := by
    have h3 : Measurable (fun ω : Vel × carlemanE0 => carlemanN ω.1) :=
      carlemanN_measurable.comp measurable_fst
    fun_prop
  exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt measurable_const h2)

/-- The far integrand is measurable in `ω`. -/
theorem distant_phi_measurable {F G : Vel × Vel → ℝ} (hF : Continuous F) (hG : Continuous G)
    (τ' V : ℝ) (n : ℕ) (y₀ : Vel) (w : Vel × Vel) :
    Measurable (fun ω => distantPhi F G τ' V n y₀ w ω) := by
  classical
  have hA : Measurable (fun q : Vel × Vel => distantPt τ' y₀ q.1 q.2 w) := by
    have e : (fun q : Vel × Vel => distantPt τ' y₀ q.1 q.2 w) =
        fun q => (carlemanN q.1, ‖q.1‖⁻¹ • q.2, (‖q.1‖⁻¹ * τ'⁻¹) • (w.1 - y₀)) :=
      funext fun q => distantPt_eq _ _ _ _ _
    rw [e]
    have h3 : Measurable (fun q : Vel × Vel => carlemanN q.1) := carlemanN_measurable.comp measurable_fst
    have h5 : Measurable (fun q : Vel × Vel => ‖q.1‖⁻¹) := measurable_fst.norm.inv
    exact h3.prodMk ((h5.smul measurable_snd).prodMk ((h5.mul_const _).smul measurable_const))
  have h1 := distant_g1_continuous.measurable.comp hA
  have h2 := distant_g2_measurable.comp hA
  have h3 := distant_g3_measurable.comp hA
  have h4 := distant_g4_measurable.comp hA
  have hψ := (distantPsi_contDiff n V).continuous.measurable
  have hFm := hF.measurable
  have hGm := hG.measurable
  have hP : Measurable (fun q : Vel × Vel => distantPhiF F G τ' V n y₀ q.1 q.2 w) := by
    unfold distantPhiF distantK distantFast distantSlow
    have hK : Measurable (fun q : Vel × Vel => (Real.pi * ‖q.1‖ ^ 2)⁻¹ *
        carlemanG2 (distantPt τ' y₀ q.1 q.2 w) * carlemanG3 (distantPt τ' y₀ q.1 q.2 w) *
        distantPsi n V (‖q.1‖ * carlemanG1 (distantPt τ' y₀ q.1 q.2 w))) :=
      (((measurable_const.mul (measurable_fst.norm.pow_const 2)).inv.mul h2).mul h3).mul
        (hψ.comp (measurable_fst.norm.mul h1))
    have hf : Measurable (fun q : Vel × Vel =>
        F (y₀ + τ' • q.1, w.2 + q.1 - τ'⁻¹ • (w.1 - y₀))) :=
      hFm.comp (by fun_prop)
    have hg : Measurable (fun q : Vel × Vel =>
        G (w.1 + (τ' * ‖q.1‖) • carlemanG4 (distantPt τ' y₀ q.1 q.2 w),
          w.2 + ‖q.1‖ • carlemanG4 (distantPt τ' y₀ q.1 q.2 w))) :=
      hGm.comp ((measurable_const.add ((measurable_const.mul measurable_fst.norm).smul h4)).prodMk
        (measurable_const.add (measurable_fst.norm.smul h4)))
    exact (hK.mul hf).mul hg
  have hY : Measurable (fun ω : Vel × carlemanE0 =>
      ((ω.1, carlemanRot carlemanE3 (carlemanN ω.1) ω.2) : Vel × Vel)) := by
    have h1 : Measurable (fun ω : Vel × carlemanE0 => carlemanN ω.1) :=
      carlemanN_measurable.comp measurable_fst
    have h2 : Measurable (fun ω : Vel × carlemanE0 => (ω.2 : Vel)) :=
      measurable_subtype_coe.comp measurable_snd
    exact measurable_fst.prodMk (distant_rot_measurable.comp (measurable_const.prodMk (h1.prodMk h2)))
  have hP' := hP.comp hY
  simp only [Function.comp_def] at hP'
  unfold distantPhi
  exact Measurable.ite distantCond_measurable hP' measurable_const

/-! ### Smoothness in the phase point -/

/-- The far integrand is `C⁸` in the phase point for every `ω`. -/
private theorem distant_phi_contDiff {F G : Vel × Vel → ℝ} (hF : ContDiff ℝ 8 F) (hG : ContDiff ℝ 8 G)
    (τ' V : ℝ) (n : ℕ) (y₀ : Vel) (ω : Vel × carlemanE0) :
    ContDiff ℝ 8 (fun w => distantPhi F G τ' V n y₀ w ω) := by
  classical
  by_cases hω : distantCond ω.1
  · have hu : ω.1 ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hω.1)
    simp only [distantPhi, hω, ite_true]
    exact distantPhiF_contDiff hF hG hu τ' V n y₀ _
  · simp only [distantPhi, hω, ite_false]
    exact contDiff_const

/-! ### The bound function -/

/-- The bound function is non-negative. -/
private theorem distantBnd_nonneg (t V : ℝ) (n : ℕ) (y₀ : Vel) (w : Vel × Vel) (ω : Vel × carlemanE0) :
    0 ≤ distantBnd t V n y₀ w ω := by
  unfold distantBnd
  split_ifs
  · have := one_le_D w.2
    have := one_le_D (distantSlow (τ t) y₀ ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w).2
    have := Wstar_pos t (w.1 - τ t • w.2) (distantFast (τ t) y₀ ω.1 w).2
    have := Wstar_pos t (w.1 - τ t • w.2)
      (distantSlow (τ t) y₀ ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w).2
    positivity
  · exact le_rfl

private theorem distant_comp_zero {j : ℕ} (L : (Vel × Vel) →L[ℝ] (Vel × Vel)) :
    (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => Vel × Vel) ℝ).compContinuousLinearMap
      (fun _ => L) = 0 := by
  ext m; simp

/-- The rescaled derivatives of the far integrand are bounded by the bound
function. -/
theorem distant_phi_deriv_bound {S : ℝ} (hS : S < 1) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {F G : Vel × Vel → ℝ}, ContDiff ℝ 8 F → ContDiff ℝ 8 G →
    ∀ (aF aG : ℕ → ℝ) (t : ℝ), t ∈ Icc 0 S →
    (∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i F z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aF k * Wstar t (z.1 - τ t • z.2) z.2) →
    (∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i G z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aG k * Wstar t (z.1 - τ t • z.2) z.2) →
    ∀ (V : ℝ), 1 ≤ V → ∀ (n : ℕ) (y₀ : Vel) (w : Vel × Vel),
    ‖(τ t)⁻¹ • (w.1 - y₀)‖ ≤ 1 / 8 → ∀ (ω : Vel × carlemanE0), ∀ j ≤ 8,
      ‖(iteratedFDeriv ℝ j (fun w => distantPhi F G (τ t) V n y₀ w ω) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        A * (∑ i ∈ Finset.range (j + 1), aF i * aG (j - i)) * distantBnd t V n y₀ w ω := by
  classical
  obtain ⟨A, hA, hjet⟩ := distant_jet hS
  refine ⟨A, hA, fun {F G} hF hG aF aG t ht hFb hGb V hV n y₀ w hc ω j hj => ?_⟩
  have hV0 : 0 < V := by linarith
  by_cases hω : distantCond ω.1
  · set y0 := carlemanRot carlemanE3 (carlemanN ω.1) ω.2 with hy0
    have e : (fun w => distantPhi F G (τ t) V n y₀ w ω) = distantPhiF F G (τ t) V n y₀ ω.1 y0 := by
      funext w'; simp only [distantPhi, hω, ite_true]; rfl
    rw [e]
    by_cases hr : distantRegion (τ t) V n y₀ ω.1 y0 w
    · have hK := (distantRegion_K hω.1.le hc hr).1
      have hb := hjet hF hG aF aG t ht hFb hGb V hV n y₀ ω.1 y0 w hω.1.le hK j hj
      have hB : distantBnd t V n y₀ w ω = (‖ω.1‖ ^ 2)⁻¹ *
          Wstar t (w.1 - τ t • w.2) (distantFast (τ t) y₀ ω.1 w).2 *
          Wstar t (w.1 - τ t • w.2) (distantSlow (τ t) y₀ ω.1 y0 w).2 *
          (D (distantSlow (τ t) y₀ ω.1 y0 w).2 / D w.2 + 1) ^ 8 := by
        unfold distantBnd
        rw [ite_eq_left ⟨hω, hr⟩]
      rw [hB]
      refine hb.trans (le_of_eq ?_)
      ring
    · rw [distantPhiF_iteratedFDeriv_eq_zero F G hV0 n y₀ ω.1 y0 hr j]
      have hB : distantBnd t V n y₀ w ω = 0 := by
        unfold distantBnd
        rw [ite_eq_right (fun h => hr h.2)]
      rw [hB, mul_zero, distant_comp_zero, norm_zero]
  · have e : (fun w => distantPhi F G (τ t) V n y₀ w ω) = fun _ => 0 := by
      funext w'; simp only [distantPhi, hω, ite_false]
    rw [e]
    have hB : distantBnd t V n y₀ w ω = 0 := by
      unfold distantBnd
      rw [ite_eq_right (fun h => hω h.1)]
    rw [hB, mul_zero]
    have h0 : iteratedFDeriv ℝ j (fun _ : Vel × Vel => (0 : ℝ)) w = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · ext m; simp
      · rw [iteratedFDeriv_const_of_ne hj0.ne']; rfl
    rw [h0, distant_comp_zero, norm_zero]

/-! ### Domination near the evaluation point -/

private theorem distant_bracket_ge (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- On the ball `|w - w₀| < τ/8`, the bound function times `D(v)⁸` is
dominated by an integrable function of `ω`, uniformly in `w`. -/
theorem distant_bnd_dom {t : ℝ} (hτ : 0 < τ t) (hτ1 : τ t ≤ 1) (V : ℝ) (n : ℕ)
    (w₀ : Vel × Vel) :
    ∃ b : Vel × carlemanE0 → ℝ, Integrable b ∧ ∀ w ∈ Metric.ball w₀ (τ t / 8),
      ∀ ω, distantBnd t V n w₀.1 w ω * D w.2 ^ 8 ≤ b ω := by
  classical
  obtain ⟨M4, hM4⟩ := carlemanK_compact.exists_bound_of_continuousOn
    (carlemanG4_contDiffOn.continuousOn.mono carlemanK_sub)
  set M4' := max M4 0
  set R0 := ‖w₀‖ + 1
  set Rad := R0 + 8 * ((n : ℝ) + 1) * (1 + M4') + 1
  obtain ⟨CB, hCB⟩ := (isCompact_closedBall (0 : Vel) Rad).exists_bound_of_continuousOn
    B_continuous.continuousOn
  obtain ⟨CD, hCD⟩ := (isCompact_closedBall (0 : Vel) Rad).exists_bound_of_continuousOn
    D_continuous.continuousOn
  obtain ⟨CH, hCH0, hCH⟩ := H_le
  set Wm := CH * max CB 0 + 1
  set Dm := max CD 1
  have hWm : 0 ≤ Wm := by positivity
  have hDm : 1 ≤ Dm := le_max_right _ _
  have hpt : ∀ (x v : Vel), ‖v‖ ≤ Rad → Wstar t x v ≤ Wm ∧ D v ≤ Dm := by
    intro x v hv
    have hb : v ∈ Metric.closedBall (0 : Vel) Rad := mem_closedBall_zero_iff.mpr hv
    constructor
    · have hB := hCB _ hb
      rw [Real.norm_eq_abs] at hB
      have h2 : B v ≤ max CB 0 := ((le_abs_self _).trans hB).trans (le_max_left _ _)
      have h1 : H t x v ≤ CH * max CB 0 :=
        (hCH t x v).trans (mul_le_mul_of_nonneg_left h2 hCH0.le)
      exact add_le_add h1 (Pstar_le_one _)
    · have := hCD _ hb
      rw [Real.norm_eq_abs] at this
      exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  set T := Metric.closedBall (0 : Vel × carlemanE0) (24 * ((n : ℝ) + 1))
  set c0 := Wm * Wm * (Dm + 1) ^ 8 * Dm ^ 8
  have hT : MeasurableSet T := measurableSet_closedBall
  have hμ : (volume : Measure (Vel × carlemanE0)) T ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨T.indicator (fun _ => c0), (integrableOn_const (C := c0) hμ).integrable_indicator hT,
    fun w hw ω => ?_⟩
  have hc0 : 0 ≤ c0 := by positivity
  have hD1 := one_le_D w.2
  unfold distantBnd
  split_ifs with hb
  swap
  · rw [zero_mul]; exact indicator_nonneg (fun _ _ => hc0) _
  obtain ⟨hcond, hreg⟩ := hb
  set u := ω.1 with hu
  set y0 := carlemanRot carlemanE3 (carlemanN u) ω.2 with hy0
  have hl1 : 1 < ‖u‖ := hcond.1
  have hl0 : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hl0
  have hww : ‖w - w₀‖ < τ t / 8 := by rw [← dist_eq_norm]; exact hw
  have hw1 : ‖w.1 - w₀.1‖ < τ t / 8 :=
    lt_of_le_of_lt (by rw [← Prod.fst_sub]; exact norm_fst_le _) hww
  have hc : ‖(τ t)⁻¹ • (w.1 - w₀.1)‖ ≤ 1 / 8 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_le_iff₀ hτ]
    linarith
  have hw2 : ‖w.2‖ ≤ R0 := by
    have h1 : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by
      calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le _
    linarith
  obtain ⟨hK, hE⟩ := distantRegion_K hl1.le hc hreg
  set p := distantPt (τ t) w₀.1 u y0 w with hp
  have hEn : 1 / 4 ≤ ‖carlemanEv p‖ := carlemanEv_norm_ge (carlemanK_sub hK)
  have hg1 : ‖carlemanEv p‖ ≤ carlemanG1 p := by
    unfold carlemanG1
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu8 : ‖u‖ ≤ 8 * ((n : ℝ) + 1) := by
    have := hreg.2.2
    nlinarith
  have hp2 : p.2.1 = ‖u‖⁻¹ • y0 := by rw [hp, distantPt_eq]
  have hK2 : ‖p.2.1‖ ≤ 3 := mem_closedBall_zero_iff.mp hK.2.1
  have hk3 : 1 + ⟪carlemanE3, carlemanN u⟫ ≠ 0 := by
    have := hcond.2; rw [real_inner_comm] at this; linarith
  have hy0n : ‖y0‖ = ‖(ω.2 : Vel)‖ := carlemanRot_norm carlemanE3_norm (carlemanN_norm hu0) hk3 _
  have hy0le : ‖y0‖ ≤ 3 * ‖u‖ := by
    rw [hp2, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hl0] at hK2
    linarith
  have hmem : ω ∈ T := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (by linarith) ?_
    show ‖(ω.2 : Vel)‖ ≤ _
    rw [← hy0n]; linarith
  rw [indicator_of_mem hmem]
  -- the velocity points
  have hg4 : ‖carlemanG4 p‖ ≤ M4' := (hM4 p hK).trans (le_max_left _ _)
  have hM4' : 0 ≤ M4' := le_max_right _ _
  have hn0 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) := by positivity
  have hfast : ‖(distantFast (τ t) w₀.1 u w).2‖ ≤ Rad := by
    simp only [distantFast]
    have h1 : ‖w.2 + u - (τ t)⁻¹ • (w.1 - w₀.1)‖ ≤ ‖w.2‖ + ‖u‖ + ‖(τ t)⁻¹ • (w.1 - w₀.1)‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_add_le w.2 u])
    have : 8 * ((n : ℝ) + 1) ≤ 8 * ((n : ℝ) + 1) * (1 + M4') := by nlinarith
    linarith
  have hslow : ‖(distantSlow (τ t) w₀.1 u y0 w).2‖ ≤ Rad := by
    simp only [distantSlow]
    have h1 : ‖w.2 + ‖u‖ • carlemanG4 p‖ ≤ ‖w.2‖ + ‖u‖ * M4' := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_norm]
      have := mul_le_mul_of_nonneg_left hg4 hl0.le
      linarith
    have h2 : ‖u‖ * M4' ≤ 8 * ((n : ℝ) + 1) * (1 + M4') := by nlinarith
    rw [← hp]
    linarith
  obtain ⟨hWf, -⟩ := hpt (w.1 - τ t • w.2) _ hfast
  obtain ⟨hWs, hDs⟩ := hpt (w.1 - τ t • w.2) _ hslow
  have hDw : D w.2 ≤ Dm := (hpt (w.1 - τ t • w.2) w.2 (by
    have : R0 ≤ Rad := by nlinarith
    linarith)).2
  have hinv : (‖u‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hDr : D (distantSlow (τ t) w₀.1 u y0 w).2 / D w.2 + 1 ≤ Dm + 1 := by
    have h1 := one_le_D (distantSlow (τ t) w₀.1 u y0 w).2
    have : D (distantSlow (τ t) w₀.1 u y0 w).2 / D w.2 ≤ D (distantSlow (τ t) w₀.1 u y0 w).2 :=
      div_le_self (by linarith) hD1
    linarith
  have hWf0 := Wstar_pos t (w.1 - τ t • w.2) (distantFast (τ t) w₀.1 u w).2
  have hWs0 := Wstar_pos t (w.1 - τ t • w.2) (distantSlow (τ t) w₀.1 u y0 w).2
  have hDr0 : 0 ≤ D (distantSlow (τ t) w₀.1 u y0 w).2 / D w.2 + 1 := by
    have := one_le_D (distantSlow (τ t) w₀.1 u y0 w).2; positivity
  have key := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hinv hWf hWf0.le zero_le_one) hWs
    hWs0.le (by positivity)) (pow_le_pow_left₀ hDr0 hDr 8) (by positivity) (by positivity))
    (pow_le_pow_left₀ (by linarith) hDw 8) (by positivity) (by positivity)
  exact key.trans_eq (by ring)

/-! ### The far part of the truncated gain -/

private theorem distant_unscale {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Vel × Vel) ℝ) {c : ℝ} (hc : 1 ≤ c) :
    ‖A‖ ≤ ‖A.compContinuousLinearMap (fun _ => frameScale c⁻¹)‖ * c ^ j := by
  have h := gainDeriv_scaled_change A c⁻¹ c
  have e : A.compContinuousLinearMap (fun _ => frameScale (c⁻¹ * c)) = A := by
    rw [inv_mul_cancel₀ (by linarith : c ≠ 0)]
    ext m
    simp [frameScale]
  rw [e, abs_of_pos (by linarith), max_eq_left hc] at h
  exact h

private theorem distant_ball_c {τ' : ℝ} (hτ : 0 < τ') {w₀ w : Vel × Vel}
    (hw : w ∈ Metric.ball w₀ (τ' / 8)) : ‖τ'⁻¹ • (w.1 - w₀.1)‖ ≤ 1 / 8 := by
  have hww : ‖w - w₀‖ < τ' / 8 := by rw [← dist_eq_norm]; exact hw
  have hw1 : ‖w.1 - w₀.1‖ < τ' / 8 :=
    lt_of_le_of_lt (by rw [← Prod.fst_sub]; exact norm_fst_le _) hww
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_le_iff₀ hτ]
  linarith

private theorem distant_sum_reflect (a b : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), b i * a (j - i) = ∑ i ∈ Finset.range (j + 1), a i * b (j - i) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show j + 1 - 1 - i = j - i by omega, show j - (j - i) = i by omega, mul_comm]

/-- The estimate (3.2) for the far part `|q| ≥ 8V` of the truncated bilinear
gain, the cutoff being frozen at the bracket `V` of the evaluation point:
Carleman's representation in the moving frame (`distant_part_split`, `distant_rep`),
differentiation under the integral (`carleman_iteratedFDeriv_integral`, with
`distant_bnd_dom`), the pointwise jet bound `distant_phi_deriv_bound` and the
counting estimate `distant_lint_bound`. -/
theorem distant_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ h l : Gas, PhaseRegular h →
    PhaseRegular l → ∀ t ∈ Icc 0 S, jetNorm h t ≠ ⊤ → jetNorm l t ≠ ⊤ →
    ∀ (n j : ℕ), j ≤ 8 → ∀ w : Vel × Vel,
      ‖(iteratedFDeriv ℝ j (gainDerivPart (fun q => 1 - gainDerivCut (bracket w.2) q) h l n t)
          w).compContinuousLinearMap (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        C * Pstar w.2 * ∑ i ∈ Finset.range (j + 1),
          (volterraNorm i h t).toReal * (volterraNorm (j - i) l t).toReal := by
  intro S hS
  obtain ⟨A, hA, hder⟩ := distant_phi_deriv_bound hS
  obtain ⟨CL, hCL, hlint⟩ := distant_lint_bound S hS
  refine ⟨2 * A * CL, by positivity, ?_⟩
  intro h l hh hl t htS hfh hfl n j hj w₀
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨htS.1, lt_of_le_of_lt htS.2 hS⟩
  have hτ : 0 < τ t := by unfold τ; linarith [ht.2]
  have hτ1 : τ t ≤ 1 := by unfold τ; linarith [ht.1]
  have hfh' : ∀ i, volterraNorm i h t ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hfh (volterra_norm_le_jetNorm i h t)
  have hfl' : ∀ i, volterraNorm i l t ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hfl (volterra_norm_le_jetNorm i l t)
  set V := bracket w₀.2 with hVdef
  have hV : 1 ≤ V := distant_bracket_ge _
  set Hm := movingFrame h t with hHm
  set Lm := movingFrame l t with hLm
  have hHd : ContDiff ℝ 8 Hm := volterra_movingFrame_contDiff hh ht
  have hLd : ContDiff ℝ 8 Lm := volterra_movingFrame_contDiff hl ht
  have hHc := hHd.continuous
  have hLc := hLd.continuous
  set aH : ℕ → ℝ := fun k => (volterraNorm k h t).toReal with haH
  set aL : ℕ → ℝ := fun k => (volterraNorm k l t).toReal with haL
  have hHb : ∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i Hm z).compContinuousLinearMap
      (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aH k * Wstar t (z.1 - τ t • z.2) z.2 :=
    fun k hk i hi z => bilinEst_scaled_le hi (hi.trans hk) (hfh' k) z
  have hLb : ∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i Lm z).compContinuousLinearMap
      (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aL k * Wstar t (z.1 - τ t • z.2) z.2 :=
    fun k hk i hi z => bilinEst_scaled_le hi (hi.trans hk) (hfl' k) z
  set y₀ := w₀.1
  set Φ1 : Vel × Vel → Vel × carlemanE0 → ℝ := fun w ω => distantPhi Hm Lm (τ t) V n y₀ w ω
  set Φ2 : Vel × Vel → Vel × carlemanE0 → ℝ := fun w ω => distantPhi Lm Hm (τ t) V n y₀ w ω
  set Φ : Vel × Vel → Vel × carlemanE0 → ℝ := fun w ω => Φ1 w ω + Φ2 w ω with hΦ
  set U := Metric.ball w₀ (τ t / 8) with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hw₀U : w₀ ∈ U := Metric.mem_ball_self (by positivity)
  -- the representation near `w₀`
  have hEq : ∀ w ∈ U, gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t w = ∫ ω, Φ w ω := by
    intro w hw
    have hc := distant_ball_c hτ hw
    have r1 := distant_rep hHc hLc hτ hτ1 hV n y₀ w hc
    have r2 := distant_rep hLc hHc hτ hτ1 hV n y₀ w hc
    rw [distant_part_split hh hl ht n V w, integral_add (distantE_integrable hHc hLc hτ.le hτ1 V n w)
      (distantE_integrable hLc hHc hτ.le hτ1 V n w), r1.2, r2.2, ← integral_add r1.1 r2.1]
  have hc1 : ∀ ω, ContDiff ℝ 8 (fun w => Φ1 w ω) := fun ω =>
    distant_phi_contDiff hHd hLd (τ t) V n y₀ ω
  have hc2 : ∀ ω, ContDiff ℝ 8 (fun w => Φ2 w ω) := fun ω =>
    distant_phi_contDiff hLd hHd (τ t) V n y₀ ω
  have hs : ∀ ω, ContDiffOn ℝ 8 (fun w => Φ w ω) U := fun ω =>
    ((hc1 ω).add (hc2 ω)).contDiffOn
  have hsm : ∀ z ∈ U, StronglyMeasurable (fun ω => Φ z ω) := fun z _ =>
    ((distant_phi_measurable hHc hLc (τ t) V n y₀ z).add
      (distant_phi_measurable hLc hHc (τ t) V n y₀ z)).stronglyMeasurable
  have hm : ∀ j ≤ 8, ∀ z ∈ U, AEStronglyMeasurable
      (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) (volume : Measure (Vel × carlemanE0)) :=
    fun j hj z hz => (carleman_sm_iteratedFDeriv hU hs hsm j hj z hz).aestronglyMeasurable
  -- the split of the derivatives
  have hsplit : ∀ j ≤ 8, ∀ z ω, iteratedFDeriv ℝ j (fun z => Φ z ω) z =
      iteratedFDeriv ℝ j (fun z => Φ1 z ω) z + iteratedFDeriv ℝ j (fun z => Φ2 z ω) z := by
    intro j hj z ω
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
    have e : (fun z => Φ z ω) = (fun z => Φ1 z ω) + (fun z => Φ2 z ω) := rfl
    rw [e]
    exact iteratedFDeriv_add_apply ((hc1 ω).contDiffAt.of_le hj') ((hc2 ω).contDiffAt.of_le hj')
  -- domination
  obtain ⟨b, hb, hbd⟩ := distant_bnd_dom hτ hτ1 V n w₀
  set MH := ∑ k ∈ Finset.range 9, ∑ i ∈ Finset.range (k + 1), aH i * aL (k - i)
  set ML := ∑ k ∈ Finset.range 9, ∑ i ∈ Finset.range (k + 1), aL i * aH (k - i)
  have hsum_le : ∀ (a c : ℕ → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ c i) → ∀ k ≤ 8,
      ∑ i ∈ Finset.range (k + 1), a i * c (k - i) ≤
        ∑ k ∈ Finset.range 9, ∑ i ∈ Finset.range (k + 1), a i * c (k - i) := by
    intro a c ha hc k hk
    exact Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (k + 1), a i * c (k - i))
      (fun k _ => Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hc _))
      (Finset.mem_range.mpr (by omega))
  have haH : ∀ i, 0 ≤ aH i := fun i => ENNReal.toReal_nonneg
  have haL : ∀ i, 0 ≤ aL i := fun i => ENNReal.toReal_nonneg
  have hone : ∀ {F G : Vel × Vel → ℝ}, ContDiff ℝ 8 F → ContDiff ℝ 8 G →
      ∀ (aF aG : ℕ → ℝ), (∀ i, 0 ≤ aF i) → (∀ i, 0 ≤ aG i) →
      (∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i F z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aF k * Wstar t (z.1 - τ t • z.2) z.2) →
      (∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i G z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aG k * Wstar t (z.1 - τ t • z.2) z.2) →
      ∀ j ≤ 8, ∀ z ∈ U, ∀ ω, ‖iteratedFDeriv ℝ j (fun w => distantPhi F G (τ t) V n y₀ w ω) z‖ ≤
        A * (∑ k ∈ Finset.range 9, ∑ i ∈ Finset.range (k + 1), aF i * aG (k - i)) * b ω := by
    intro F G hF hG aF aG haF haG hFb hGb j hj z hz ω
    have hD1 := one_le_D z.2
    have h1 := distant_unscale (iteratedFDeriv ℝ j (fun w => distantPhi F G (τ t) V n y₀ w ω) z) hD1
    have h2 := hder hF hG aF aG t htS hFb hGb V hV n y₀ z (distant_ball_c hτ hz) ω j hj
    have hfb := distantBnd_nonneg t V n y₀ z ω
    have hSl := hsum_le aF aG haF haG j hj
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), aF i * aG (j - i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (haF i) (haG _)
    have hDj : D z.2 ^ j ≤ D z.2 ^ 8 := pow_le_pow_right₀ hD1 hj
    have hbz := hbd z hz ω
    calc _ ≤ A * (∑ i ∈ Finset.range (j + 1), aF i * aG (j - i)) * distantBnd t V n y₀ z ω *
          D z.2 ^ j := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ ≤ A * (∑ k ∈ Finset.range 9, ∑ i ∈ Finset.range (k + 1), aF i * aG (k - i)) *
          (distantBnd t V n y₀ z ω * D z.2 ^ 8) := by
          rw [mul_assoc _ (distantBnd t V n y₀ z ω)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hSl hA)
            (mul_le_mul_of_nonneg_left hDj hfb) (mul_nonneg hfb (pow_nonneg (by linarith) _))
            (mul_nonneg hA (hS0.trans hSl))
      _ ≤ _ := mul_le_mul_of_nonneg_left hbz (mul_nonneg hA (hS0.trans hSl))
  have hbint : Integrable (fun ω => (A * MH + A * ML) * b ω) (volume : Measure (Vel × carlemanE0)) :=
    hb.const_mul _
  have hbd' : ∀ j ≤ 8, ∀ z ∈ U, ∀ ω,
      ‖iteratedFDeriv ℝ j (fun z => Φ z ω) z‖ ≤ (A * MH + A * ML) * b ω := by
    intro j hj z hz ω
    rw [hsplit j hj z ω, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (hone hHd hLd aH aL haH haL hHb hLb j hj z hz ω)
      (hone hLd hHd aL aH haL haH hLb hHb j hj z hz ω))
  -- differentiation under the integral
  have key : iteratedFDeriv ℝ j (gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t) w₀ =
      ∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) w₀ := by
    have hev : gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t =ᶠ[𝓝 w₀]
        fun w => ∫ ω, Φ w ω := eventually_of_mem (hU.mem_nhds hw₀U) hEq
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    exact carleman_iteratedFDeriv_integral hU hs hm hbint hbd' j hj w₀ hw₀U
  have hGi : Integrable (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) w₀)
      (volume : Measure (Vel × carlemanE0)) :=
    hbint.mono' (hm j hj w₀ hw₀U) (Eventually.of_forall fun ω => hbd' j hj w₀ hw₀U ω)
  set Sm := ∑ i ∈ Finset.range (j + 1), aH i * aL (j - i) with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun i _ => mul_nonneg (haH i) (haL _)
  set Lc := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w₀.2)⁻¹) with hLc
  rw [key]
  have e : (∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) w₀).compContinuousLinearMap
      (fun _ => frameScale (D w₀.2)⁻¹) =
        ∫ ω, Lc (iteratedFDeriv ℝ j (fun z => Φ z ω) w₀) := by
    rw [ContinuousLinearMap.integral_comp_comm Lc hGi]
    rfl
  rw [e]
  have hc0 : ‖(τ t)⁻¹ • (w₀.1 - y₀)‖ ≤ 1 / 8 := by
    rw [show w₀.1 - y₀ = 0 from sub_self _, smul_zero, norm_zero]; norm_num
  have hpt : ∀ ω, ‖Lc (iteratedFDeriv ℝ j (fun z => Φ z ω) w₀)‖ₑ ≤
      ENNReal.ofReal (2 * A * Sm) * ENNReal.ofReal (distantBnd t V n y₀ w₀ ω) := by
    intro ω
    rw [hsplit j hj w₀ ω, map_add]
    have h1 := hder hHd hLd aH aL t htS hHb hLb V hV n y₀ w₀ hc0 ω j hj
    have h2 := hder hLd hHd aL aH t htS hLb hHb V hV n y₀ w₀ hc0 ω j hj
    rw [distant_sum_reflect aH aL j] at h2
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans ?_)
    have h1' : ‖Lc (iteratedFDeriv ℝ j (fun z => Φ1 z ω) w₀)‖ ≤
        A * Sm * distantBnd t V n y₀ w₀ ω := h1
    have h2' : ‖Lc (iteratedFDeriv ℝ j (fun z => Φ2 z ω) w₀)‖ ≤
        A * Sm * distantBnd t V n y₀ w₀ ω := h2
    linarith
  have hle := (eNorm_integral_le_lintegral_eNorm
    (μ := (volume : Measure (Vel × carlemanE0)))
    (fun ω => Lc (iteratedFDeriv ℝ j (fun z => Φ z ω) w₀))).trans
    ((lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
  have hle2 := hle.trans (mul_le_mul' le_rfl (hlint t htS n w₀))
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by have := (Pstar_pos w₀.2).le; positivity)] at hle2
  refine hle2.trans (le_of_eq ?_)
  ring

end BoltzmannBlowup.Torus
