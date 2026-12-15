module

public import BoltzmannBlowup.Torus.Regularity.DistantGeometry

/-!
# Carleman's representation of the distant gain in the moving frame (§3.2, `eq:carl`)

* `distantE F G`: the integrand of the far part of the gain as a function of the
  two outgoing velocities, with the partition `Θ` making the first one the
  faster.
* `distant_part_split`: the far part `gainDerivPart (1 - gainDerivCut V)` of the
  truncated gain is `∫ distantE H L + ∫ distantE L H` (the partition `Θ(T) + Θ(-T)`
  and the exchange of the outgoing velocities).
* `distant_rep`: near `w₀ = (y₀, v₀)` (`|y - y₀| ≤ τ/8`), Carleman's
  representation with the shift `c = (y - y₀)/τ` turns `∫ distantE F G` into
  `∫ distantPhi F G (w, ω) dω`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Geometry of the outgoing velocities -/

/-- `|v' - v|² + |w' - v|² = |v - w|²`. -/
private theorem distant_post_sq (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖postV v w σ - v‖ ^ 2 + ‖postW v w σ - v‖ ^ 2 = ‖v - w‖ ^ 2 := by
  have e1 : postV v w σ - v = (1 / 2 : ℝ) • ((w - v) + ‖v - w‖ • σ) := by
    simp only [postV]; module
  have e2 : postW v w σ - v = (1 / 2 : ℝ) • ((w - v) - ‖v - w‖ • σ) := by
    simp only [postW]; module
  set d := w - v
  have hd : ‖d‖ = ‖v - w‖ := by rw [← norm_neg]; simp [d]
  have hrs : ‖‖v - w‖ • σ‖ = ‖v - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one]
  have hp := norm_add_sq_real d (‖v - w‖ • σ)
  have hm := norm_sub_sq_real d (‖v - w‖ • σ)
  rw [e1, e2, norm_smul, norm_smul, mul_pow, mul_pow, hp, hm, hrs, hd]
  norm_num
  ring

/-- The faster outgoing velocity is at distance at most `|v - w|`. -/
private theorem distant_postV_le (v w σ : Vel) (hσ : ‖σ‖ = 1) : ‖postV v w σ - v‖ ≤ ‖v - w‖ := by
  have := distant_post_sq v w σ hσ
  have h2 : ‖postV v w σ - v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by nlinarith [sq_nonneg ‖postW v w σ - v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- The second outgoing offset is at most the relative velocity: `|w' - v| ≤ |v - w|`. -/
private theorem distant_postW_le (v w σ : Vel) (hσ : ‖σ‖ = 1) : ‖postW v w σ - v‖ ≤ ‖v - w‖ := by
  have := distant_post_sq v w σ hσ
  have h2 : ‖postW v w σ - v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by nlinarith [sq_nonneg ‖postV v w σ - v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-! ### The integrand in the outgoing velocities -/

/-- The integrand of the far part of the gain in the outgoing velocities
`(a, b)`, at the moving-frame point `w = (y, v)`: `ψ(|q|) Θ(T) F(y + τ(a-v), a)
G(y + τ(b-v), b)`, `|q|² = |a-v|² + |b-v|²`, `T = (|a-v|² - |b-v|²)/|q|²`. -/
def distantE (F G : Vel × Vel → ℝ) (τ' V : ℝ) (n : ℕ) (w : Vel × Vel) (a b : Vel) : ℝ :=
  distantPsi n V (Real.sqrt (‖a - w.2‖ ^ 2 + ‖b - w.2‖ ^ 2)) *
    carlemanTheta ((‖a - w.2‖ ^ 2 - ‖b - w.2‖ ^ 2) / (‖a - w.2‖ ^ 2 + ‖b - w.2‖ ^ 2)) *
    F (w.1 + τ' • (a - w.2), a) * G (w.1 + τ' • (b - w.2), b)

/-- The far integrand `distantE` is jointly measurable in the two outgoing velocities. -/
private theorem distantE_measurable {F G : Vel × Vel → ℝ} (hF : Continuous F) (hG : Continuous G)
    (τ' V : ℝ) (n : ℕ) (w : Vel × Vel) :
    Measurable (Function.uncurry (distantE F G τ' V n w)) := by
  have hψ : Measurable (distantPsi n V) := (distantPsi_contDiff n V).continuous.measurable
  have hΘ : Measurable carlemanTheta := carlemanTheta_contDiff.continuous.measurable
  have h1 : Measurable (fun p : Vel × Vel => ‖p.1 - w.2‖ ^ 2) := by fun_prop
  have h2 : Measurable (fun p : Vel × Vel => ‖p.2 - w.2‖ ^ 2) := by fun_prop
  have hFm : Measurable (fun p : Vel × Vel => F (w.1 + τ' • (p.1 - w.2), p.1)) :=
    hF.measurable.comp (by fun_prop)
  have hGm : Measurable (fun p : Vel × Vel => G (w.1 + τ' • (p.2 - w.2), p.2)) :=
    hG.measurable.comp (by fun_prop)
  exact (((hψ.comp (Real.continuous_sqrt.measurable.comp (h1.add h2))).mul
    (hΘ.comp ((h1.sub h2).div (h1.add h2)))).mul hFm).mul hGm

/-- The partner velocities with `|v - w| ≤ R` form a set of finite measure. -/
private theorem distant_ball_finite (v : Vel) (R : ℝ) :
    collisionMeasure (Metric.closedBall v R ×ˢ (univ : Set (Metric.sphere (0 : Vel) 1))) ≠ ⊤ := by
  rw [collisionMeasure, Measure.prod_prod, smul_apply, smul_eq_mul]
  refine (ENNReal.mul_lt_top measure_closedBall_lt_top
    (ENNReal.mul_lt_top ?_ (measure_lt_top _ _))).ne
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))

/-- The integrand is integrable over the collision variables. -/
theorem distantE_integrable {F G : Vel × Vel → ℝ} (hF : Continuous F) (hG : Continuous G)
    {τ' : ℝ} (hτ0 : 0 ≤ τ') (hτ1 : τ' ≤ 1) (V : ℝ) (n : ℕ) (w : Vel × Vel) :
    Integrable (fun p : CollisionSpace =>
      distantE F G τ' V n w (postV w.2 p.1 p.2.val) (postW w.2 p.1 p.2.val)) collisionMeasure := by
  set R := 2 * ((n : ℝ) + 1) with hR
  obtain ⟨CF, hCF⟩ := (isCompact_closedBall w R).exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall w R).exists_bound_of_continuousOn hG.continuousOn
  set K := Metric.closedBall w.2 R ×ˢ (univ : Set (Metric.sphere (0 : Vel) 1)) with hK
  have hKm : MeasurableSet K := measurableSet_closedBall.prod MeasurableSet.univ
  have hpm : Measurable (fun p : CollisionSpace => (postV w.2 p.1 p.2.val, postW w.2 p.1 p.2.val)) := by
    unfold postV postW; fun_prop
  refine Integrable.mono' (g := K.indicator (fun _ => CF * CG)) ?_
    ((distantE_measurable hF hG τ' V n w).comp hpm).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  · exact (integrableOn_const (distant_ball_finite w.2 R)).integrable_indicator hKm
  · have hσ : ‖(p.2.val : Vel)‖ = 1 := by simp
    set a := postV w.2 p.1 p.2.val
    set b := postW w.2 p.1 p.2.val
    have hsq := distant_post_sq w.2 p.1 p.2.val hσ
    have hCF0 : 0 ≤ CF := (norm_nonneg _).trans (hCF w (Metric.mem_closedBall_self (by positivity)))
    have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG w (Metric.mem_closedBall_self (by positivity)))
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]
      have hpR : ‖w.2 - p.1‖ ≤ R := by
        have := hp.1
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this
        exact this
      have hmem : ∀ c : Vel, ‖c - w.2‖ ≤ R → (w.1 + τ' • (c - w.2), c) ∈ Metric.closedBall w R := by
        intro c hc
        rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
        refine max_le ?_ hc
        rw [norm_smul, Real.norm_of_nonneg hτ0]
        nlinarith [norm_nonneg (c - w.2)]
      have ha := hCF _ (hmem a ((distant_postV_le w.2 p.1 p.2.val hσ).trans hpR))
      have hb := hCG _ (hmem b ((distant_postW_le w.2 p.1 p.2.val hσ).trans hpR))
      unfold distantE
      rw [norm_mul, norm_mul, norm_mul]
      have hψ := distantPsi_mem n V (Real.sqrt (‖a - w.2‖ ^ 2 + ‖b - w.2‖ ^ 2))
      have hθ0 := carlemanTheta_nonneg ((‖a - w.2‖ ^ 2 - ‖b - w.2‖ ^ 2) / (‖a - w.2‖ ^ 2 + ‖b - w.2‖ ^ 2))
      have hθ1 := carlemanTheta_le_one ((‖a - w.2‖ ^ 2 - ‖b - w.2‖ ^ 2) / (‖a - w.2‖ ^ 2 + ‖b - w.2‖ ^ 2))
      rw [Real.norm_of_nonneg hψ.1, Real.norm_of_nonneg hθ0]
      calc _ ≤ 1 * 1 * CF * CG := by gcongr; exact hψ.2
        _ = CF * CG := by ring
    · rw [indicator_of_notMem hp]
      have hpR : R < ‖w.2 - p.1‖ := by
        by_contra hle
        exact hp ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact not_lt.mp hle,
          mem_univ _⟩
      have hr : R ≤ Real.sqrt (‖a - w.2‖ ^ 2 + ‖b - w.2‖ ^ 2) := by
        rw [hsq, Real.sqrt_sq (norm_nonneg _)]; exact hpR.le
      unfold distantE
      rw [distantPsi_eq_zero_of_ge hr]
      simp

/-! ### The near/far splitting into the two partition pieces -/

/-- The pointwise partition between the two outgoing velocities. -/
private theorem distant_split_point (F G : Vel × Vel → ℝ) (τ' V : ℝ) (n : ℕ) (w : Vel × Vel) (q σ : Vel)
    (hσ : ‖σ‖ = 1) :
    distantPsi n V ‖q‖ * (F (w + (τ' • postV 0 q σ, postV 0 q σ)) *
        G (w + (τ' • postW 0 q σ, postW 0 q σ))) =
      distantE F G τ' V n w (w.2 + postV 0 q σ) (w.2 + postW 0 q σ) +
        distantE G F τ' V n w (w.2 + postW 0 q σ) (w.2 + postV 0 q σ) := by
  have hsq := distant_post_sq 0 q σ hσ
  simp only [sub_zero, zero_sub, norm_neg] at hsq
  unfold distantE
  simp only [add_sub_cancel_left]
  rw [add_comm (‖postW 0 q σ‖ ^ 2) (‖postV 0 q σ‖ ^ 2), hsq, Real.sqrt_sq (norm_nonneg _)]
  have hT : (‖postW 0 q σ‖ ^ 2 - ‖postV 0 q σ‖ ^ 2) / ‖q‖ ^ 2 =
      -((‖postV 0 q σ‖ ^ 2 - ‖postW 0 q σ‖ ^ 2) / ‖q‖ ^ 2) := by rw [← neg_div, neg_sub]
  rw [hT]
  have hw : ∀ a : Vel, w + (τ' • a, a) = (w.1 + τ' • a, w.2 + a) := fun a => rfl
  rw [hw, hw]
  have hΘ := carlemanTheta_add_neg ((‖postV 0 q σ‖ ^ 2 - ‖postW 0 q σ‖ ^ 2) / ‖q‖ ^ 2)
  linear_combination (-(distantPsi n V ‖q‖ * F (w.1 + τ' • postV 0 q σ, w.2 + postV 0 q σ) *
    G (w.1 + τ' • postW 0 q σ, w.2 + postW 0 q σ))) * hΘ

/-- The far part of the truncated gain as the sum of the two partition
pieces, each with the faster outgoing velocity first. -/
theorem distant_part_split {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) (V : ℝ) (w : Vel × Vel) :
    gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t w =
      ∫ p, (distantE (movingFrame h t) (movingFrame l t) (τ t) V n w (postV w.2 p.1 p.2.val)
          (postW w.2 p.1 p.2.val) +
        distantE (movingFrame l t) (movingFrame h t) (τ t) V n w (postV w.2 p.1 p.2.val)
          (postW w.2 p.1 p.2.val)) ∂collisionMeasure := by
  set Hm := movingFrame h t
  set Lm := movingFrame l t
  have hHc : Continuous Hm := (volterra_movingFrame_contDiff hh ht).continuous
  have hLc : Continuous Lm := (volterra_movingFrame_contDiff hl ht).continuous
  have hτ0 : 0 ≤ τ t := by unfold τ; linarith [ht.2]
  have hτ1 : τ t ≤ 1 := by unfold τ; linarith [ht.1]
  set E1 := distantE Hm Lm (τ t) V n w
  set E2 := distantE Lm Hm (τ t) V n w
  -- the shift to relative variables
  have h1 : gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t w =
      ∫ p, (E1 (postV w.2 p.1 p.2.val) (postW w.2 p.1 p.2.val) +
        E2 (postW w.2 p.1 p.2.val) (postV w.2 p.1 p.2.val)) ∂collisionMeasure := by
    rw [gainReg_integral_shift w.2 (fun p => E1 (postV w.2 p.1 p.2.val) (postW w.2 p.1 p.2.val) +
        E2 (postW w.2 p.1 p.2.val) (postV w.2 p.1 p.2.val))]
    unfold gainDerivPart
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [gainReg_postV_shift, gainReg_postW_shift]
    rw [distantPsi_eq]
    exact distant_split_point Hm Lm (τ t) V n w p.1 p.2.val (by simp)
  rw [h1, integral_add (distantE_integrable hHc hLc hτ0 hτ1 V n w) ?_,
    integral_add (distantE_integrable hHc hLc hτ0 hτ1 V n w) (distantE_integrable hLc hHc hτ0 hτ1 V n w)]
  · congr 1
    have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
        collisionMeasure collisionMeasure :=
      (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
    rw [← hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Prod.map, id, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
    rfl
  · have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
        collisionMeasure collisionMeasure :=
      (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
    have hi := distantE_integrable hLc hHc hτ0 hτ1 V n w
    rw [← hp.integrable_comp_emb (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)] at hi
    refine hi.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Prod.map, id, coe_neg_sphere, postV, postW, smul_neg,
      sub_eq_add_neg, neg_neg]
    rfl

/-! ### Carleman's representation with the shift `c = (y - y₀)/τ` -/

/-- The condition on `ũ` under which the integrand is given by the smooth
formula: `|ũ| > 1` and `⟪â, e₃⟫ > -1`. -/
def distantCond (u : Vel) : Prop := 1 < ‖u‖ ∧ -1 < ⟪carlemanN u, carlemanE3⟫

open scoped Classical in
/-- The integrand of the far part in the variables `ω = (ũ, s) ∈ ℝ³ × E₀`. -/
def distantPhi (F G : Vel × Vel → ℝ) (τ' V : ℝ) (n : ℕ) (y₀ : Vel) (w : Vel × Vel)
    (ω : Vel × carlemanE0) : ℝ :=
  if distantCond ω.1 then distantPhiF F G τ' V n y₀ ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w else 0

/-- Normalisation is invariant under positive scaling. -/
private theorem distant_N_smul {a : ℝ} (ha : 0 < a) (w : Vel) : carlemanN (a • w) = carlemanN w := by
  unfold carlemanN
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]

/-- The rotation `R(a, b)` is linear: it commutes with scalar multiplication. -/
private theorem distant_Rot_smul (a b : Vel) (c : ℝ) (y : Vel) :
    carlemanRot a b (c • y) = c • carlemanRot a b y := (carlemanRotL a b).map_smul c y

/-- The pointwise identity between Carleman's integrand and the smooth formula,
for `ũ ∈ carlemanGood c`. -/
private theorem distant_point (F G : Vel × Vel → ℝ) {τ' V : ℝ} (hτ : 0 < τ') (hV : 1 ≤ V) (n : ℕ)
    (y₀ : Vel) (w : Vel × Vel) (hc : ‖τ'⁻¹ • (w.1 - y₀)‖ ≤ 1 / 8) (ω : Vel × carlemanE0)
    (hg : ω.1 ∈ carlemanGood (τ'⁻¹ • (w.1 - y₀))) :
    carlemanJ ‖ω.1 - τ'⁻¹ • (w.1 - y₀)‖ ‖(ω.2 : Vel)‖ *
        distantE F G τ' V n w (w.2 + (ω.1 - τ'⁻¹ • (w.1 - y₀)))
          (w.2 + carlemanY (τ'⁻¹ • (w.1 - y₀)) ω.1 ω.2) =
      distantPhi F G τ' V n y₀ w ω := by
  set c := τ'⁻¹ • (w.1 - y₀) with hc_def
  set u := ω.1 with hu_def
  set s : Vel := (ω.2 : Vel) with hs_def
  obtain ⟨hu0, huc, hNu, hNuc, h1, h2⟩ := carlemanGood_data hg
  have hY : ‖carlemanY c u s‖ = ‖s‖ := carlemanY_norm hg s
  have ha0 : 0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
  have hE1 : w.2 + (u - c) - w.2 = u - c := add_sub_cancel_left _ _
  have hE2 : w.2 + carlemanY c u s - w.2 = carlemanY c u s := add_sub_cancel_left _ _
  unfold distantPhi
  split_ifs with hcond
  · set lam := ‖u‖ with hlam
    have hl1 : 1 < lam := hcond.1
    have hl0 : 0 < lam := by linarith
    set y0 := carlemanRot carlemanE3 (carlemanN u) s with hy0_def
    have hy0 : ‖y0‖ = ‖s‖ := carlemanRot_norm carlemanE3_norm hNu h1 s
    set p := distantPt τ' y₀ u y0 w with hp_def
    have hp : p = (carlemanN u, lam⁻¹ • y0, lam⁻¹ • c) := by
      rw [hp_def, distantPt_eq, hc_def, smul_smul]
    have hcl : ‖lam⁻¹ • c‖ ≤ 1 / 8 := by
      rw [norm_smul, norm_inv, norm_norm]
      calc lam⁻¹ * ‖c‖ ≤ 1 * (1 / 8) :=
            mul_le_mul (inv_le_one_of_one_le₀ hl1.le) hc (norm_nonneg _) zero_le_one
        _ = 1 / 8 := one_mul _
    have hEv : carlemanEv p = lam⁻¹ • (u - c) := by
      rw [hp]
      unfold carlemanEv
      simp only
      rw [carlemanClamp_eq hcl, carlemanN, smul_sub]
    have hEn : ‖carlemanEv p‖ = lam⁻¹ * ‖u - c‖ := by rw [hEv, norm_smul, norm_inv, norm_norm]
    have hσn : ‖p.2.1‖ = lam⁻¹ * ‖s‖ := by
      rw [hp]; simp only; rw [norm_smul, norm_inv, norm_norm, hy0]
    set r := Real.sqrt (‖u - c‖ ^ 2 + ‖s‖ ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hg1 : carlemanG1 p = lam⁻¹ * r := by
      unfold carlemanG1
      rw [hEn, hσn, show (lam⁻¹ * ‖u - c‖) ^ 2 + (lam⁻¹ * ‖s‖) ^ 2 =
        lam⁻¹ ^ 2 * (‖u - c‖ ^ 2 + ‖s‖ ^ 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hg2 : carlemanG2 p = (lam⁻¹ * ‖u - c‖ * (lam⁻¹ * r))⁻¹ := by
      unfold carlemanG2; rw [hEn, hg1]
    have hg3 : carlemanG3 p = carlemanTheta ((‖u - c‖ ^ 2 - ‖s‖ ^ 2) / (‖u - c‖ ^ 2 + ‖s‖ ^ 2)) := by
      unfold carlemanG3
      rw [hEn, hσn]
      congr 1
      have hl2 : lam⁻¹ ≠ 0 := inv_ne_zero hl0.ne'
      rw [mul_pow, mul_pow, ← mul_sub, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hl2)]
    have hN : carlemanN (carlemanEv p) = carlemanN (u - c) := by
      rw [hEv]; exact distant_N_smul (inv_pos.mpr hl0) _
    have hg4 : lam • carlemanG4 p = carlemanY c u s := by
      unfold carlemanG4
      rw [hN, hp]
      simp only
      rw [distant_Rot_smul, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
      rfl
    have hFp : distantFast τ' y₀ u w = (w.1 + τ' • (u - c), w.2 + (u - c)) := by
      refine Prod.ext ?_ ?_
      · simp only [distantFast, hc_def, smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
        abel
      · simp only [distantFast, hc_def]; abel
    have hGp : distantSlow τ' y₀ u y0 w = (w.1 + τ' • carlemanY c u s, w.2 + carlemanY c u s) := by
      simp only [distantSlow, ← hp_def, ← hlam, mul_smul, hg4]
    unfold distantPhiF
    rw [hFp, hGp]
    unfold distantE distantK carlemanJ
    rw [hE1, hE2, hY, hg2, hg3, hg1, ← mul_assoc lam, mul_inv_cancel₀ hl0.ne', one_mul, ← hr]
    have hl : ‖ω.1‖ = lam := rfl
    field_simp
    rw [hl]
    field_simp
  · have hu1 : ‖u‖ ≤ 1 := by
      by_contra hlt
      exact hcond ⟨not_le.mp hlt, hg.1.2⟩
    have hz : distantE F G τ' V n w (w.2 + (u - c)) (w.2 + carlemanY c u s) = 0 := by
      unfold distantE
      rw [hE1, hE2, hY]
      by_cases h3 : 3 * ‖u - c‖ ^ 2 < ‖s‖ ^ 2
      · have hΘ : carlemanTheta ((‖u - c‖ ^ 2 - ‖s‖ ^ 2) / (‖u - c‖ ^ 2 + ‖s‖ ^ 2)) = 0 := by
          apply carlemanTheta_eq_zero
          have hb : 0 < ‖u - c‖ ^ 2 + ‖s‖ ^ 2 := by positivity
          rw [div_le_iff₀ hb]
          nlinarith
        rw [hΘ]; ring
      · have hψ : distantPsi n V (Real.sqrt (‖u - c‖ ^ 2 + ‖s‖ ^ 2)) = 0 := by
          apply distantPsi_eq_zero_of_le (by linarith)
          have hac : ‖u - c‖ ≤ 9 / 8 := (norm_sub_le _ _).trans (by linarith)
          have hsq : ‖u - c‖ ^ 2 + ‖s‖ ^ 2 ≤ (8 * V) ^ 2 := by
            have : ‖u - c‖ ^ 2 ≤ (9 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hac 2
            nlinarith
          calc Real.sqrt (‖u - c‖ ^ 2 + ‖s‖ ^ 2) ≤ Real.sqrt ((8 * V) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 8 * V := Real.sqrt_sq (by linarith)
        rw [hψ]; ring
    rw [hz, mul_zero]

open scoped Classical in
/-- Carleman's representation of the far integrand near `w₀ = (y₀, v₀)`. -/
theorem distant_rep {F G : Vel × Vel → ℝ} (hF : Continuous F) (hG : Continuous G) {τ' V : ℝ}
    (hτ : 0 < τ') (hτ1 : τ' ≤ 1) (hV : 1 ≤ V) (n : ℕ) (y₀ : Vel) (w : Vel × Vel)
    (hc : ‖τ'⁻¹ • (w.1 - y₀)‖ ≤ 1 / 8) :
    Integrable (distantPhi F G τ' V n y₀ w) ∧
      ∫ p, distantE F G τ' V n w (postV w.2 p.1 p.2.val) (postW w.2 p.1 p.2.val) ∂collisionMeasure =
        ∫ ω, distantPhi F G τ' V n y₀ w ω := by
  set c := τ'⁻¹ • (w.1 - y₀) with hc_def
  have hi := distantE_integrable hF hG hτ.le hτ1 V n w
  have hm := distantE_measurable hF hG τ' V n w
  have hrep := carleman_integral_rep w.2 c hm hi
  have hint := carleman_integrable_rep w.2 c hm hi
  have hae0 : ∀ᵐ ω ∂(volume : Measure (Vel × carlemanE0)), ω.1 ∈ carlemanGood c := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (carlemanGood_ae c)
  have hae : (fun ω : Vel × carlemanE0 => if ω.1 ∈ carlemanGood c then
      carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * distantE F G τ' V n w (w.2 + (ω.1 - c))
        (w.2 + carlemanY c ω.1 ω.2) else 0) =ᵐ[volume] distantPhi F G τ' V n y₀ w := by
    filter_upwards [hae0] with ω hω
    simp only [hω, ite_true]
    exact distant_point F G hτ hV n y₀ w hc ω hω
  exact ⟨hint.congr hae, hrep.trans (integral_congr_ae hae)⟩

/-- The scaled geometry in terms of `(ũ, s)` when the clamp is inactive. -/
theorem distant_geo_data {τ' : ℝ} {y₀ : Vel} {w : Vel × Vel} (hc : ‖τ'⁻¹ • (w.1 - y₀)‖ ≤ 1 / 8)
    {u s : Vel} (hcond : distantCond u) (hg : u ∈ carlemanGood (τ'⁻¹ • (w.1 - y₀))) :
    ‖carlemanRot carlemanE3 (carlemanN u) s‖ = ‖s‖ ∧
    carlemanEv (distantPt τ' y₀ u (carlemanRot carlemanE3 (carlemanN u) s) w) =
      ‖u‖⁻¹ • (u - τ'⁻¹ • (w.1 - y₀)) ∧
    carlemanG1 (distantPt τ' y₀ u (carlemanRot carlemanE3 (carlemanN u) s) w) =
      ‖u‖⁻¹ * Real.sqrt (‖u - τ'⁻¹ • (w.1 - y₀)‖ ^ 2 + ‖s‖ ^ 2) ∧
    ‖u‖ • carlemanG4 (distantPt τ' y₀ u (carlemanRot carlemanE3 (carlemanN u) s) w) =
      carlemanY (τ'⁻¹ • (w.1 - y₀)) u s := by
  set c := τ'⁻¹ • (w.1 - y₀) with hc_def
  obtain ⟨hu0, huc, hNu, hNuc, h1, h2⟩ := carlemanGood_data hg
  set lam := ‖u‖ with hlam
  have hl1 : 1 < lam := hcond.1
  have hl0 : 0 < lam := by linarith
  set y0 := carlemanRot carlemanE3 (carlemanN u) s with hy0_def
  have hy0 : ‖y0‖ = ‖s‖ := carlemanRot_norm carlemanE3_norm hNu h1 s
  set p := distantPt τ' y₀ u y0 w with hp_def
  have hp : p = (carlemanN u, lam⁻¹ • y0, lam⁻¹ • c) := by
    rw [hp_def, distantPt_eq, hc_def, smul_smul]
  have hcl : ‖lam⁻¹ • c‖ ≤ 1 / 8 := by
    rw [norm_smul, norm_inv, norm_norm]
    calc lam⁻¹ * ‖c‖ ≤ 1 * (1 / 8) :=
          mul_le_mul (inv_le_one_of_one_le₀ hl1.le) hc (norm_nonneg _) zero_le_one
      _ = 1 / 8 := one_mul _
  have hEv : carlemanEv p = lam⁻¹ • (u - c) := by
    rw [hp]
    unfold carlemanEv
    simp only
    rw [carlemanClamp_eq hcl, carlemanN, smul_sub]
  have hEn : ‖carlemanEv p‖ = lam⁻¹ * ‖u - c‖ := by rw [hEv, norm_smul, norm_inv, norm_norm]
  have hσn : ‖p.2.1‖ = lam⁻¹ * ‖s‖ := by
    rw [hp]; simp only; rw [norm_smul, norm_inv, norm_norm, hy0]
  have hg1 : carlemanG1 p = lam⁻¹ * Real.sqrt (‖u - c‖ ^ 2 + ‖s‖ ^ 2) := by
    unfold carlemanG1
    rw [hEn, hσn, show (lam⁻¹ * ‖u - c‖) ^ 2 + (lam⁻¹ * ‖s‖) ^ 2 =
      lam⁻¹ ^ 2 * (‖u - c‖ ^ 2 + ‖s‖ ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hN : carlemanN (carlemanEv p) = carlemanN (u - c) := by
    rw [hEv]; exact distant_N_smul (inv_pos.mpr hl0) _
  have hg4 : lam • carlemanG4 p = carlemanY c u s := by
    unfold carlemanG4
    rw [hN, hp]
    simp only
    rw [distant_Rot_smul, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    rfl
  exact ⟨hy0, hEv, hg1, hg4⟩

end BoltzmannBlowup.Torus
