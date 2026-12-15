module

public import BoltzmannBlowup.Torus.Regularity.GainTruncated

/-!
# The truncated gain in relative variables and the near part (§3.2, `eq:dergain`)

In the moving frame `w = (y, v)`, `y = x + τ v`, the truncated gain is
`∫ χ_n(q) H(w + (τ q⁺, q⁺)) L(w + (τ q⁻, q⁻)) dq dσ` with `H, L` the moving
frames of `h, l` and `q± = v' - v, w' - v` (`gainDeriv_rep`). The phase point
enters only through translations, so the derivatives fall on `H` and `L`.

`gainDerivPart c` adds a radial weight `c(q)`. With the cutoff
`gainDerivCut V = 1` on `|q| ≤ 8V`, `= 0` on `|q| ≥ 16V`, the truncated gain
splits into a near part (`|q| ≤ 16 V`) and a far part (`|q| ≥ 8 V`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The moving-frame offset `(τ q⁺, q⁺)` of the outgoing velocity `v' = v + q⁺`. -/
def gainDerivA (t : ℝ) (ω : CollisionSpace) : Vel × Vel :=
  (τ t • postV 0 ω.1 ω.2.val, postV 0 ω.1 ω.2.val)

/-- The moving-frame offset `(τ q⁻, q⁻)` of the outgoing velocity `w' = v + q⁻`. -/
def gainDerivB (t : ℝ) (ω : CollisionSpace) : Vel × Vel :=
  (τ t • postW 0 ω.1 ω.2.val, postW 0 ω.1 ω.2.val)

/-- The offsets are continuous. -/
private theorem gainDerivA_continuous (t : ℝ) : Continuous (gainDerivA t) := by
  unfold gainDerivA postV; fun_prop

/-- The offsets are continuous. -/
private theorem gainDerivB_continuous (t : ℝ) : Continuous (gainDerivB t) := by
  unfold gainDerivB postW; fun_prop

/-- The product of the moving-frame values of `h` and `l` at the phase point
`p.1` shifted by the offsets `p.2`. -/
def gainDerivPair (h l : Gas) (t : ℝ) (p : (Vel × Vel) × ((Vel × Vel) × (Vel × Vel))) : ℝ :=
  movingFrame h t (p.1 + p.2.1) * movingFrame l t (p.1 + p.2.2)

/-- The pair is `C⁸`. -/
private theorem gainDerivPair_contDiff {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : ContDiff ℝ 8 (gainDerivPair h l t) :=
  ((volterra_movingFrame_contDiff hh ht).comp (contDiff_fst.add (contDiff_fst.comp contDiff_snd))).mul
    ((volterra_movingFrame_contDiff hl ht).comp (contDiff_fst.add (contDiff_snd.comp contDiff_snd)))

/-- The part of the truncated bilinear gain with the radial weight `c(q)`, in
the moving frame and relative variables. -/
def gainDerivPart (c : Vel → ℝ) (h l : Gas) (n : ℕ) (t : ℝ) (w : Vel × Vel) : ℝ :=
  ∫ ω, (gainRegCut n ω.1 * c ω.1) * gainDerivPair h l t (w, (gainDerivA t ω, gainDerivB t ω)) ∂collisionMeasure

/-- The truncated gain in the moving frame and relative variables. -/
theorem gainDeriv_rep (h l : Gas) (n : ℕ) (t : ℝ) (w : Vel × Vel) :
    movingFrame (gainDerivTrunc h l n) t w = gainDerivPart (fun _ => 1) h l n t w := by
  show gainDerivTrunc h l n t (w.1 - τ t • w.2) w.2 = _
  unfold gainDerivTrunc gainDerivPart
  rw [gainReg_integral_shift w.2]
  congr 1
  funext p
  simp only [gainTerm_kappa, gainReg_postV_shift, gainReg_postW_shift, add_sub_cancel_left, mul_one,
    gainDerivPair, movingFrame, gainDerivA, gainDerivB, Prod.fst_add, Prod.snd_add]
  congr 2
  · rw [smul_add]; abel_nf
  · rw [smul_add]; abel_nf

/-- The inclusion of the phase point `w ↦ (w, 0)`. -/
def gainDerivι : (Vel × Vel) →L[ℝ] (Vel × Vel) × ((Vel × Vel) × (Vel × Vel)) :=
  ContinuousLinearMap.inl ℝ (Vel × Vel) ((Vel × Vel) × (Vel × Vel))

private theorem gainDeriv_phi_eq (c : Vel → ℝ) (h l : Gas) (n : ℕ) (t : ℝ) (ω : CollisionSpace) :
    (fun z => (gainRegCut n ω.1 * c ω.1) * gainDerivPair h l t (z, (gainDerivA t ω, gainDerivB t ω))) =
      fun z => (gainRegCut n ω.1 * c ω.1) •
        ((fun y => gainDerivPair h l t (y + ((0 : Vel × Vel), (gainDerivA t ω, gainDerivB t ω)))) ∘
          gainDerivι) z := by
  funext z
  simp [gainDerivι, smul_eq_mul]

/-- The phase derivatives of the weighted integrand. -/
private theorem gainDeriv_phi_iteratedFDeriv {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (c : Vel → ℝ) {j : ℕ} (hj : j ≤ 8) (n : ℕ)
    (z : Vel × Vel) (ω : CollisionSpace) :
    iteratedFDeriv ℝ j
        (fun z => (gainRegCut n ω.1 * c ω.1) * gainDerivPair h l t (z, (gainDerivA t ω, gainDerivB t ω))) z =
      (gainRegCut n ω.1 * c ω.1) • (iteratedFDeriv ℝ j (gainDerivPair h l t)
        (z, (gainDerivA t ω, gainDerivB t ω))).compContinuousLinearMap (fun _ => gainDerivι) := by
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (8 : ℕ) := by exact_mod_cast hj
  have hc : ContDiff ℝ (8 : ℕ)
      (fun y => gainDerivPair h l t (y + ((0 : Vel × Vel), (gainDerivA t ω, gainDerivB t ω)))) :=
    (gainDerivPair_contDiff hh hl ht).comp (contDiff_id.add contDiff_const)
  rw [gainDeriv_phi_eq, iteratedFDeriv_const_smul_apply'
    ((hc.comp gainDerivι.contDiff).contDiffAt.of_le hj'), gainDerivι.iteratedFDeriv_comp_right hc z hj',
    iteratedFDeriv_comp_add_right]
  simp [gainDerivι]

/-! ### Smoothness and the derivative formula -/

/-- The support `|q| ≤ 2(n+1)` of the truncation. -/
def gainDerivK (n : ℕ) : Set CollisionSpace :=
  Metric.closedBall (0 : Vel) (2 * ((n : ℝ) + 1)) ×ˢ univ

/-- The support of the truncation is compact. -/
private theorem gainDerivK_compact (n : ℕ) : IsCompact (gainDerivK n) :=
  (isCompact_closedBall _ _).prod isCompact_univ

/-- The support of the truncation is measurable. -/
private theorem gainDerivK_measurable (n : ℕ) : MeasurableSet (gainDerivK n) :=
  measurableSet_closedBall.prod MeasurableSet.univ

/-- The support of the truncation has finite measure. -/
private theorem gainDerivK_finite (n : ℕ) : collisionMeasure (gainDerivK n) ≠ ⊤ := by
  rw [gainDerivK, collisionMeasure, Measure.prod_prod, smul_apply, smul_eq_mul]
  refine (ENNReal.mul_lt_top measure_closedBall_lt_top
    (ENNReal.mul_lt_top ?_ (measure_lt_top _ _))).ne
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))

/-- The truncation vanishes off its support. -/
private theorem gainDerivK_out {n : ℕ} {ω : CollisionSpace} (hω : ω ∉ gainDerivK n) : gainRegCut n ω.1 = 0 := by
  have h2 : 2 * ((n : ℝ) + 1) ≤ ‖ω.1‖ := by
    simp only [gainDerivK, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ, and_true,
      not_le] at hω
    exact hω.le
  exact gainRegCut_eq_zero h2

/-- The derivatives of the weighted integrand are jointly continuous. -/
private theorem gainDeriv_integrand_continuous {c : Vel → ℝ} (hc : Continuous c) {h l : Gas}
    (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {j : ℕ} (hj : j ≤ 8) :
    Continuous (fun q : (Vel × Vel) × CollisionSpace =>
      (gainRegCut n q.2.1 * c q.2.1) • (iteratedFDeriv ℝ j (gainDerivPair h l t)
        (q.1, (gainDerivA t q.2, gainDerivB t q.2))).compContinuousLinearMap (fun _ => gainDerivι)) := by
  have h1 : Continuous (fun q : (Vel × Vel) × CollisionSpace =>
      iteratedFDeriv ℝ j (gainDerivPair h l t) (q.1, (gainDerivA t q.2, gainDerivB t q.2))) :=
    ((gainDerivPair_contDiff hh hl ht).continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
      (continuous_fst.prodMk (((gainDerivA_continuous t).comp continuous_snd).prodMk
        ((gainDerivB_continuous t).comp continuous_snd)))
  have h2 : Continuous (fun q : (Vel × Vel) × CollisionSpace => gainRegCut n q.2.1 * c q.2.1) :=
    ((gainRegCut_continuous n).comp (continuous_fst.comp continuous_snd)).mul
      (hc.comp (continuous_fst.comp continuous_snd))
  exact h2.smul ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => gainDerivι)).continuous.comp h1)

/-- The derivatives of the weighted integrand at a fixed phase point are
continuous in the collision variables. -/
private theorem gainDeriv_integrand_continuous' {c : Vel → ℝ} (hc : Continuous c) {h l : Gas}
    (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {j : ℕ} (hj : j ≤ 8) (w : Vel × Vel) :
    Continuous (fun ω : CollisionSpace =>
      (gainRegCut n ω.1 * c ω.1) • (iteratedFDeriv ℝ j (gainDerivPair h l t)
        (w, (gainDerivA t ω, gainDerivB t ω))).compContinuousLinearMap (fun _ => gainDerivι)) := by
  have h1 : Continuous (fun ω : CollisionSpace =>
      iteratedFDeriv ℝ j (gainDerivPair h l t) (w, (gainDerivA t ω, gainDerivB t ω))) :=
    ((gainDerivPair_contDiff hh hl ht).continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
      (continuous_const.prodMk ((gainDerivA_continuous t).prodMk (gainDerivB_continuous t)))
  have h2 : Continuous (fun ω : CollisionSpace => gainRegCut n ω.1 * c ω.1) :=
    ((gainRegCut_continuous n).comp continuous_fst).mul (hc.comp continuous_fst)
  exact h2.smul ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => gainDerivι)).continuous.comp h1)

/-- The weighted part of the truncated gain is `C⁸` in the moving frame, and
its derivatives are the integrals of the derivatives of the integrand. -/
theorem gainDeriv_part_deriv {c : Vel → ℝ} (hc : Continuous c) {h l : Gas} (hh : PhaseRegular h)
    (hl : PhaseRegular l) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ContDiff ℝ 8 (gainDerivPart c h l n t) ∧ ∀ j ≤ 8, ∀ w,
      iteratedFDeriv ℝ j (gainDerivPart c h l n t) w =
        ∫ ω, (gainRegCut n ω.1 * c ω.1) • (iteratedFDeriv ℝ j (gainDerivPair h l t)
          (w, (gainDerivA t ω, gainDerivB t ω))).compContinuousLinearMap (fun _ => gainDerivι)
          ∂collisionMeasure := by
  set Φ : ℝ → Vel × Vel → CollisionSpace → ℝ := fun _ z ω =>
    (gainRegCut n ω.1 * c ω.1) * gainDerivPair h l t (z, (gainDerivA t ω, gainDerivB t ω)) with hΦ
  have hcont := fun j (hj : j ≤ 8) => gainDeriv_integrand_continuous hc hh hl ht n hj
  have hK := collReg_compact_integral (μ := collisionMeasure) (Φ := Φ) (K := gainDerivK n) (N := 8)
    (gainDerivK_compact n) (gainDerivK_measurable n) (gainDerivK_finite n)
    (fun s _ ω _ => contDiff_const.mul ((gainDerivPair_contDiff hh hl ht).comp
      (contDiff_id.prodMk contDiff_const)))
    (fun j hj => ((hcont j hj).comp continuous_snd).continuousOn.congr fun q _ =>
      gainDeriv_phi_iteratedFDeriv hh hl ht c hj n q.2.1 q.2.2)
  have hset : gainDerivPart c h l n t = fun z => ∫ ω in gainDerivK n, Φ 0 z ω ∂collisionMeasure := by
    funext z
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro ω hω
      simp [hΦ, gainDerivK_out hω]
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  refine ⟨by rw [hset]; exact hK.1.1 0 h0, fun j hj w => ?_⟩
  rw [hset, hK.2 0 h0 j hj w, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Eventually.of_forall fun ω =>
      gainDeriv_phi_iteratedFDeriv hh hl ht c hj n w ω)
  · intro ω hω
    rw [gainDeriv_phi_iteratedFDeriv hh hl ht c hj n w ω, gainDerivK_out hω, zero_mul, zero_smul]

/-! ### Integrability and the near/far splitting -/

/-- A continuous function vanishing off the truncation support is integrable. -/
private theorem gainDeriv_integrable_of_cont {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {F : CollisionSpace → E} (hF : Continuous F) (h0 : ∀ ω ∉ gainDerivK n, F ω = 0) :
    Integrable F collisionMeasure := by
  obtain ⟨M, hM⟩ := (gainDerivK_compact n).exists_bound_of_continuousOn hF.continuousOn
  have hon : IntegrableOn F (gainDerivK n) collisionMeasure :=
    Measure.integrableOn_of_bounded (M := M) (gainDerivK_finite n)
      hF.aestronglyMeasurable
      ((ae_restrict_iff' (gainDerivK_measurable n)).mpr (Eventually.of_forall hM))
  refine (integrableOn_iff_integrable_of_support_subset fun ω hω => ?_).mp hon
  by_contra hn
  exact hω (h0 ω hn)

/-- The weighted integrand is integrable. -/
private theorem gainDeriv_part_integrable {c : Vel → ℝ} (hc : Continuous c) {h l : Gas} (hh : PhaseRegular h)
    (hl : PhaseRegular l) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) (w : Vel × Vel) :
    Integrable (fun ω => (gainRegCut n ω.1 * c ω.1) *
      gainDerivPair h l t (w, (gainDerivA t ω, gainDerivB t ω))) collisionMeasure := by
  refine gainDeriv_integrable_of_cont (n := n) ?_ fun ω hω => by rw [gainDerivK_out hω]; ring
  exact (((gainRegCut_continuous n).comp continuous_fst).mul (hc.comp continuous_fst)).mul
    ((gainDerivPair_contDiff hh hl ht).continuous.comp (continuous_const.prodMk
      ((gainDerivA_continuous t).prodMk (gainDerivB_continuous t))))

/-- The smooth near/far cutoff: `1` for `|q| ≤ 8V`, `0` for `|q| ≥ 16V`. -/
def gainDerivCut (V : ℝ) (q : Vel) : ℝ := Real.smoothTransition (2 - ‖q‖ / (8 * V))

/-- The cutoff is continuous. -/
theorem gainDerivCut_continuous (V : ℝ) : Continuous (gainDerivCut V) := by
  unfold gainDerivCut
  exact Real.smoothTransition.continuous.comp (by fun_prop)

/-- The cutoff is between zero and one. -/
private theorem gainDerivCut_mem (V : ℝ) (q : Vel) : 0 ≤ gainDerivCut V q ∧ gainDerivCut V q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes for `|q| ≥ 16 V`. -/
private theorem gainDerivCut_eq_zero {V : ℝ} (hV : 0 < V) {q : Vel} (hq : 16 * V ≤ ‖q‖) :
    gainDerivCut V q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ‖q‖ / (8 * V) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- The truncated gain is the sum of its near and far parts. -/
theorem gainDeriv_part_split {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) (V : ℝ) (w : Vel × Vel) :
    gainDerivPart (fun _ => 1) h l n t w =
      gainDerivPart (gainDerivCut V) h l n t w + gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t w := by
  have hc' : Continuous (fun q : Vel => 1 - gainDerivCut V q) :=
    continuous_const.sub (gainDerivCut_continuous V)
  unfold gainDerivPart
  rw [← integral_add (gainDeriv_part_integrable (gainDerivCut_continuous V) hh hl ht n w)
    (gainDeriv_part_integrable hc' hh hl ht n w)]
  congr 1
  funext ω
  ring

/-! ### Rescaled position directions -/

/-- The norm of the rescaling. -/
private theorem gainDeriv_frameScale_norm (r : ℝ) : ‖frameScale r‖ ≤ max |r| 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [frameScale, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.norm_def, norm_smul,
    Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)
  · calc ‖z.2‖ = 1 * ‖z.2‖ := (one_mul _).symm
      _ ≤ max |r| 1 * max ‖z.1‖ ‖z.2‖ :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)

/-- Composition of rescalings. -/
private theorem gainDeriv_frameScale_comp (a b : ℝ) :
    (frameScale a).comp (frameScale b) = frameScale (a * b) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, frameScale, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_smul]

/-- Changing the rescaling of the position directions from `a` to `a b`. -/
theorem gainDeriv_scaled_change {i : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin i => Vel × Vel) ℝ) (a b : ℝ) :
    ‖A.compContinuousLinearMap (fun _ => frameScale (a * b))‖ ≤
      ‖A.compContinuousLinearMap (fun _ => frameScale a)‖ * max |b| 1 ^ i := by
  have e : A.compContinuousLinearMap (fun _ => frameScale (a * b)) =
      (A.compContinuousLinearMap (fun _ => frameScale a)).compContinuousLinearMap
        (fun _ => frameScale b) := by
    ext m
    simp [← gainDeriv_frameScale_comp]
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (gainDeriv_frameScale_norm b) i)
    (norm_nonneg _)

/-- The slice of the pair at fixed offsets. -/
private theorem gainDeriv_pair_slice {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {j : ℕ} (hj : j ≤ 8) (w a b : Vel × Vel) :
    (iteratedFDeriv ℝ j (gainDerivPair h l t) (w, (a, b))).compContinuousLinearMap
        (fun _ => gainDerivι) =
      iteratedFDeriv ℝ j (fun z => movingFrame h t (z + a) * movingFrame l t (z + b)) w := by
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (8 : ℕ) := by exact_mod_cast hj
  have hc : ContDiff ℝ (8 : ℕ)
      (fun y => gainDerivPair h l t (y + ((0 : Vel × Vel), (a, b)))) :=
    (gainDerivPair_contDiff hh hl ht).comp (contDiff_id.add contDiff_const)
  have e : (fun z => movingFrame h t (z + a) * movingFrame l t (z + b)) =
      (fun y => gainDerivPair h l t (y + ((0 : Vel × Vel), (a, b)))) ∘ gainDerivι := by
    funext z
    simp [gainDerivPair, gainDerivι]
  rw [e, gainDerivι.iteratedFDeriv_comp_right hc w hj', iteratedFDeriv_comp_add_right]
  simp [gainDerivι]

/-- A rescaled derivative of a translate: the rescaling at `w` costs the ratio
of the widths at the translated point and at `w`. -/
private theorem gainDeriv_shift_bound {h : Gas} {t : ℝ} {i : ℕ} (hi : i ≤ 8) (hfin : volterraNorm i h t ≠ ⊤)
    (w a : Vel × Vel) :
    ‖(iteratedFDeriv ℝ i (fun z => movingFrame h t (z + a)) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ ≤
      (volterraNorm i h t).toReal * Wstar t ((w + a).1 - τ t • (w + a).2) (w + a).2 *
        max (D (w + a).2 / D w.2) 1 ^ i := by
  rw [iteratedFDeriv_comp_add_right]
  have hD1 : 0 < D (w + a).2 := lt_of_lt_of_le one_pos (one_le_D _)
  have hD2 : 0 < D w.2 := lt_of_lt_of_le one_pos (one_le_D _)
  have e : (D w.2)⁻¹ = (D (w + a).2)⁻¹ * (D (w + a).2 / D w.2) := by
    field_simp
  rw [e]
  refine (gainDeriv_scaled_change _ _ _).trans ?_
  rw [abs_of_pos (div_pos hD1 hD2)]
  exact mul_le_mul_of_nonneg_right (bilinEst_scaled_le le_rfl hi hfin (w + a)) (by positivity)

/-! ### Elementary bounds -/

private theorem gainDeriv_one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem gainDeriv_norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

private theorem gainDeriv_bracket_le (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  nlinarith only [bracket_sq v, bracket_pos v, norm_nonneg v]

/-- The bracket under a displacement. -/
private theorem gainDeriv_bracket_add (v b : Vel) : bracket (v + b) ≤ 2 * bracket v + ‖b‖ := by
  linarith [gainDeriv_bracket_le (v + b), norm_add_le v b, gainDeriv_norm_le_bracket v,
    gainDeriv_one_le_bracket v]

/-- The offsets are at most the relative velocity. -/
private theorem gainDeriv_norm_postV (q σ : Vel) (hσ : ‖σ‖ = 1) : ‖postV 0 q σ‖ ≤ ‖q‖ := by
  have hq : ‖(0 : Vel) - q‖ = ‖q‖ := by rw [zero_sub, norm_neg]
  simp only [postV, hq, zero_add]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := norm_add_le q (‖q‖ • σ)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one] at this
  linarith

/-- The offsets are at most the relative velocity. -/
private theorem gainDeriv_norm_postW (q σ : Vel) (hσ : ‖σ‖ = 1) : ‖postW 0 q σ‖ ≤ ‖q‖ := by
  have hq : ‖(0 : Vel) - q‖ = ‖q‖ := by rw [zero_sub, norm_neg]
  simp only [postW, hq, zero_add]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := norm_sub_le q (‖q‖ • σ)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one] at this
  linarith

/-- The width is doubling: `D(u) ≤ 90 D(v)` when `⟨u⟩ ≤ 18 ⟨v⟩`. -/
private theorem gainDeriv_D_double {u v : Vel} (h : bracket u ≤ 18 * bracket v) : D u ≤ 90 * D v := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  have hbv := gainDeriv_one_le_bracket v
  have hbu := gainDeriv_one_le_bracket u
  set bu := bracket u
  set bv := bracket v
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : bu ^ ((2 : ℝ) / 3) ≤ 18 * bv ^ ((2 : ℝ) / 3) := by
    calc bu ^ ((2 : ℝ) / 3) ≤ (18 * bv) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h (by norm_num)
      _ = 18 ^ ((2 : ℝ) / 3) * bv ^ ((2 : ℝ) / 3) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 18 ^ (1 : ℝ) * bv ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (by positivity)
      _ = 18 * bv ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
  have hL1 : 1 ≤ Real.log (Real.exp 1 + bv) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hlog18 : Real.log 18 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : 5 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
      linarith
    have : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith
  have h2 : Real.log (Real.exp 1 + bu) ≤ 5 * Real.log (Real.exp 1 + bv) := by
    calc Real.log (Real.exp 1 + bu) ≤ Real.log (18 * (Real.exp 1 + bv)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 18 + Real.log (Real.exp 1 + bv) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith
  have hL0 : 0 ≤ Real.log (Real.exp 1 + bu) := by
    have : 1 ≤ Real.exp 1 + bu := by linarith
    exact Real.log_nonneg this
  have h3 : Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24) ≤
      5 * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24) := by
    calc Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24)
        ≤ (5 * Real.log (Real.exp 1 + bv)) ^ ((1 : ℝ) / 24) :=
          Real.rpow_le_rpow hL0 h2 (by norm_num)
      _ = 5 ^ ((1 : ℝ) / 24) * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 5 ^ (1 : ℝ) * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (by have : 0 ≤ Real.log (Real.exp 1 + bv) := by linarith
                positivity)
      _ = _ := by rw [Real.rpow_one]
  have hA : 0 ≤ bu ^ ((2 : ℝ) / 3) := by positivity
  have hB : 0 ≤ Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24) := by positivity
  calc bu ^ ((2 : ℝ) / 3) * Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24)
      ≤ (18 * bv ^ ((2 : ℝ) / 3)) * (5 * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24)) :=
        mul_le_mul h1 h3 hB (by positivity)
    _ = _ := by ring

/-! ### The near part -/

/-- The gain of `W_*` in relative variables: `∫ W_*(v + q⁺) W_*(v + q⁻) ≲_S P_*(v)`. -/
private theorem gainDeriv_WW : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ x v : Vel,
    ∫⁻ ω, ENNReal.ofReal (Wstar t x (v + postV 0 ω.1 ω.2.val)) *
      ENNReal.ofReal (Wstar t x (v + postW 0 ω.1 ω.2.val)) ∂collisionMeasure ≤
      ENNReal.ofReal (C * Pstar v) := by
  intro S hS
  obtain ⟨Cg, hCg, hgain⟩ := jetEst_mixed_gain S hS
  refine ⟨2 * Cg, by positivity, fun t ht x v => ?_⟩
  set F : Vel → Vel → ℝ≥0∞ := jetEstMixPair t x with hF
  have hpt : ∀ a b : Vel, ENNReal.ofReal (Wstar t x a) * ENNReal.ofReal (Wstar t x b) ≤
      F a b + F b a := by
    intro a b
    by_cases hab : bracket a ≤ bracket b
    · refine le_trans ?_ le_self_add
      simp only [hF, jetEstMixPair, ite_eq_left hab]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (collReg_Wstar_le_W _ _ _)) le_rfl
    · refine le_trans ?_ le_add_self
      have hba : bracket b ≤ bracket a := (not_le.mp hab).le
      simp only [hF, jetEstMixPair, ite_eq_left hba]
      rw [mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (collReg_Wstar_le_W _ _ _)) le_rfl
  have hmp : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft v)
        (MeasurableEquiv.refl (Metric.sphere (0 : Vel) 1))) collisionMeasure collisionMeasure := by
    unfold collisionMeasure
    exact (measurePreserving_add_left volume v).prod (MeasurePreserving.id _)
  set G : CollisionSpace → ℝ≥0∞ := fun p => ENNReal.ofReal (Wstar t x (postV v p.1 p.2.val)) *
    ENNReal.ofReal (Wstar t x (postW v p.1 p.2.val)) with hG
  have hshift : ∫⁻ ω, ENNReal.ofReal (Wstar t x (v + postV 0 ω.1 ω.2.val)) *
      ENNReal.ofReal (Wstar t x (v + postW 0 ω.1 ω.2.val)) ∂collisionMeasure =
      ∫⁻ p, G p ∂collisionMeasure := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) G]
    congr 1
    funext ω
    simp [hG, MeasurableEquiv.prodCongr, gainReg_postV_shift, gainReg_postW_shift]
  have hV : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW' : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  have hmF : Measurable (fun p : CollisionSpace =>
      F (postV v p.1 p.2.val) (postW v p.1 p.2.val)) :=
    jetEst_mixPair_measurable_comp t x hV hW'
  rw [hshift]
  calc ∫⁻ p, G p ∂collisionMeasure
      ≤ ∫⁻ p, (F (postV v p.1 p.2.val) (postW v p.1 p.2.val) +
          F (postW v p.1 p.2.val) (postV v p.1 p.2.val)) ∂collisionMeasure :=
        lintegral_mono fun p => hpt _ _
    _ = 2 * ∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure := by
        rw [lintegral_add_left hmF, ← lintegral_collision_swap v F, two_mul]
    _ ≤ 2 * ENNReal.ofReal (Cg * Pstar v) := mul_le_mul' le_rfl (hgain t ht x v)
    _ = ENNReal.ofReal (2 * Cg * Pstar v) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          mul_assoc]

/-- The pointwise bound of the near integrand: on `|q| ≤ 16 V` both outgoing
brackets are `O(V)`, so the rescaling costs a bounded factor. -/
private theorem gainDeriv_near_pointwise {h l : Gas} (hh : PhaseRegular h) (hl : PhaseRegular l) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hfh : ∀ i, volterraNorm i h t ≠ ⊤) (hfl : ∀ i, volterraNorm i l t ≠ ⊤)
    {j : ℕ} (hj : j ≤ 8) (w : Vel × Vel) (ω : CollisionSpace)
    (hω : ‖ω.1‖ ≤ 16 * bracket w.2) :
    ‖(iteratedFDeriv ℝ j (fun z => movingFrame h t (z + gainDerivA t ω) *
        movingFrame l t (z + gainDerivB t ω)) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ ≤
      256 * 90 ^ 8 * (∑ i ∈ Finset.range (j + 1),
        (volterraNorm i h t).toReal * (volterraNorm (j - i) l t).toReal) *
        (Wstar t (w.1 - τ t • w.2) (w.2 + postV 0 ω.1 ω.2.val) *
          Wstar t (w.1 - τ t • w.2) (w.2 + postW 0 ω.1 ω.2.val)) := by
  have hF : ContDiff ℝ 8 (fun z => movingFrame h t (z + gainDerivA t ω)) :=
    (volterra_movingFrame_contDiff hh ht).comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ 8 (fun z => movingFrame l t (z + gainDerivB t ω)) :=
    (volterra_movingFrame_contDiff hl ht).comp (contDiff_id.add contDiff_const)
  have hD0 : 0 < D w.2 := lt_of_lt_of_le one_pos (one_le_D _)
  refine (bilinEst_scaled_mul hF hG (inv_ne_zero hD0.ne') w hj).trans ?_
  have hσ : ‖(ω.2.val : Vel)‖ = 1 := by simp
  set Wp := Wstar t (w.1 - τ t • w.2) (w.2 + postV 0 ω.1 ω.2.val)
  set Wm := Wstar t (w.1 - τ t • w.2) (w.2 + postW 0 ω.1 ω.2.val)
  have hWp : 0 ≤ Wp := (Wstar_pos _ _ _).le
  have hWm : 0 ≤ Wm := (Wstar_pos _ _ _).le
  -- the ratio of the widths
  have hratio : ∀ b : Vel, ‖b‖ ≤ ‖ω.1‖ → max (D (w.2 + b) / D w.2) 1 ≤ 90 := by
    intro b hb
    have hbr : bracket (w.2 + b) ≤ 18 * bracket w.2 := by
      have := gainDeriv_bracket_add w.2 b
      linarith
    have := gainDeriv_D_double hbr
    refine max_le ?_ (by norm_num)
    rw [div_le_iff₀ hD0]
    exact this
  have hA1 : (w + gainDerivA t ω).1 - τ t • (w + gainDerivA t ω).2 = w.1 - τ t • w.2 := by
    simp only [gainDerivA, Prod.fst_add, Prod.snd_add, smul_add]; abel
  have hB1 : (w + gainDerivB t ω).1 - τ t • (w + gainDerivB t ω).2 = w.1 - τ t • w.2 := by
    simp only [gainDerivB, Prod.fst_add, Prod.snd_add, smul_add]; abel
  have hrp := hratio _ (gainDeriv_norm_postV ω.1 _ hσ)
  have hrm := hratio _ (gainDeriv_norm_postW ω.1 _ hσ)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := gainDeriv_shift_bound (h := h) (t := t) (i := i) (by omega) (hfh i) w (gainDerivA t ω)
  have h2 := gainDeriv_shift_bound (h := l) (t := t) (i := j - i) (by omega) (hfl (j - i)) w
    (gainDerivB t ω)
  rw [hA1] at h1
  rw [hB1] at h2
  have e1 : (w + gainDerivA t ω).2 = w.2 + postV 0 ω.1 ω.2.val := rfl
  have e2 : (w + gainDerivB t ω).2 = w.2 + postW 0 ω.1 ω.2.val := rfl
  rw [e1] at h1
  rw [e2] at h2
  set Ni := (volterraNorm i h t).toReal
  set Nk := (volterraNorm (j - i) l t).toReal
  have hNi : 0 ≤ Ni := ENNReal.toReal_nonneg
  have hNk : 0 ≤ Nk := ENNReal.toReal_nonneg
  have hp1 : max (D (w.2 + postV 0 ω.1 ω.2.val) / D w.2) 1 ^ i ≤ 90 ^ i :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) hrp i
  have hp2 : max (D (w.2 + postW 0 ω.1 ω.2.val) / D w.2) 1 ^ (j - i) ≤ 90 ^ (j - i) :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) hrm (j - i)
  have h1' : ‖(iteratedFDeriv ℝ i (fun z => movingFrame h t (z + gainDerivA t ω)) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)‖ ≤ Ni * Wp * 90 ^ i :=
    h1.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
  have h2' : ‖(iteratedFDeriv ℝ (j - i) (fun z => movingFrame l t (z + gainDerivB t ω)) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)‖ ≤ Nk * Wm * 90 ^ (j - i) :=
    h2.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
  have hch : ((j.choose i : ℕ) : ℝ) ≤ 256 := by
    have := Nat.choose_le_two_pow j i
    have h8 : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj
    have : j.choose i ≤ 256 := this.trans (h8.trans (by norm_num))
    exact_mod_cast this
  have h90 : (90 : ℝ) ^ i * 90 ^ (j - i) ≤ 90 ^ 8 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((j.choose i : ℕ) : ℝ) *
        ‖(iteratedFDeriv ℝ i (fun z => movingFrame h t (z + gainDerivA t ω)) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ *
        ‖(iteratedFDeriv ℝ (j - i) (fun z => movingFrame l t (z + gainDerivB t ω)) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖
      ≤ 256 * (Ni * Wp * 90 ^ i) * (Nk * Wm * 90 ^ (j - i)) :=
        mul_le_mul (mul_le_mul hch h1' (norm_nonneg _) (by norm_num)) h2' (norm_nonneg _)
          (by positivity)
    _ = 256 * (90 ^ i * 90 ^ (j - i)) * (Ni * Nk) * (Wp * Wm) := by ring
    _ ≤ 256 * 90 ^ 8 * (Ni * Nk) * (Wp * Wm) := by gcongr

/-- The estimate (3.2) for the near part `|q| ≤ 16 V` of the truncated gain,
the cutoff being frozen at the bracket `V` of the evaluation point: both
outgoing brackets are `O(V)`, so the position derivatives cost `D(V)`, and
`Q⁺(W_*, W_*) ≲_S P_*` (`gainDeriv_WW`). -/
theorem gainDeriv_near_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ h l : Gas, PhaseRegular h →
    PhaseRegular l → ∀ t ∈ Icc 0 S, jetNorm h t ≠ ⊤ → jetNorm l t ≠ ⊤ →
    ∀ (n j : ℕ), j ≤ 8 → ∀ w : Vel × Vel,
      ‖(iteratedFDeriv ℝ j (gainDerivPart (gainDerivCut (bracket w.2)) h l n t) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        C * Pstar w.2 * ∑ i ∈ Finset.range (j + 1),
          (volterraNorm i h t).toReal * (volterraNorm (j - i) l t).toReal := by
  intro S hS
  obtain ⟨Cw, hCw, hWW⟩ := gainDeriv_WW S hS
  refine ⟨256 * 90 ^ 8 * Cw, by positivity, ?_⟩
  intro h l hh hl t htS hfh hfl n j hj w
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨htS.1, lt_of_le_of_lt htS.2 hS⟩
  have hfh' : ∀ i, volterraNorm i h t ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hfh (volterra_norm_le_jetNorm i h t)
  have hfl' : ∀ i, volterraNorm i l t ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hfl (volterra_norm_le_jetNorm i l t)
  set V := bracket w.2 with hV
  set Sm := ∑ i ∈ Finset.range (j + 1), (volterraNorm i h t).toReal * (volterraNorm (j - i) l t).toReal
  have hSm : 0 ≤ Sm := Finset.sum_nonneg fun i _ => by positivity
  set Lc := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w.2)⁻¹) with hLc
  set G : CollisionSpace → ContinuousMultilinearMap ℝ (fun _ : Fin j => Vel × Vel) ℝ :=
    fun ω => (gainRegCut n ω.1 * gainDerivCut V ω.1) • (iteratedFDeriv ℝ j (gainDerivPair h l t)
      (w, (gainDerivA t ω, gainDerivB t ω))).compContinuousLinearMap (fun _ => gainDerivι) with hG
  have hGc : Continuous G :=
    gainDeriv_integrand_continuous' (gainDerivCut_continuous V) hh hl ht n hj w
  have hGi : Integrable G collisionMeasure :=
    gainDeriv_integrable_of_cont (n := n) hGc fun ω hω => by simp [hG, gainDerivK_out hω]
  rw [(gainDeriv_part_deriv (gainDerivCut_continuous V) hh hl ht n).2 j hj w]
  have e : (∫ ω, G ω ∂collisionMeasure).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹) = ∫ ω, Lc (G ω) ∂collisionMeasure := by
    rw [ContinuousLinearMap.integral_comp_comm Lc hGi]
    rfl
  rw [e]
  set x₀ := w.1 - τ t • w.2
  have hpt : ∀ ω : CollisionSpace, ‖Lc (G ω)‖ₑ ≤ ENNReal.ofReal (256 * 90 ^ 8 * Sm) *
      (ENNReal.ofReal (Wstar t x₀ (w.2 + postV 0 ω.1 ω.2.val)) *
        ENNReal.ofReal (Wstar t x₀ (w.2 + postW 0 ω.1 ω.2.val))) := by
    intro ω
    by_cases hω : ‖ω.1‖ ≤ 16 * V
    · have eG : Lc (G ω) = (gainRegCut n ω.1 * gainDerivCut V ω.1) •
          (iteratedFDeriv ℝ j (fun z => movingFrame h t (z + gainDerivA t ω) *
            movingFrame l t (z + gainDerivB t ω)) w).compContinuousLinearMap
            (fun _ => frameScale (D w.2)⁻¹) := by
        rw [hG, map_smul, gainDeriv_pair_slice hh hl ht hj]
        rfl
      rw [eG, ← ofReal_norm, ← ENNReal.ofReal_mul (Wstar_pos _ _ _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul]
      have hc1 : ‖gainRegCut n ω.1 * gainDerivCut V ω.1‖ ≤ 1 := by
        rw [norm_mul, Real.norm_of_nonneg (gainRegCut_mem _ _).1,
          Real.norm_of_nonneg (gainDerivCut_mem _ _).1]
        exact (mul_le_mul (gainRegCut_mem _ _).2 (gainDerivCut_mem _ _).2 (gainDerivCut_mem _ _).1
          zero_le_one).trans_eq (one_mul 1)
      have hb := gainDeriv_near_pointwise hh hl ht hfh' hfl' hj w ω hω
      calc ‖gainRegCut n ω.1 * gainDerivCut V ω.1‖ * ‖(iteratedFDeriv ℝ j (fun z =>
            movingFrame h t (z + gainDerivA t ω) * movingFrame l t (z + gainDerivB t ω)) w).compContinuousLinearMap
            (fun _ => frameScale (D w.2)⁻¹)‖
          ≤ 1 * (256 * 90 ^ 8 * Sm * (Wstar t x₀ (w.2 + postV 0 ω.1 ω.2.val) *
              Wstar t x₀ (w.2 + postW 0 ω.1 ω.2.val))) :=
            mul_le_mul hc1 hb (norm_nonneg _) zero_le_one
        _ = _ := by ring
    · have hz : gainDerivCut V ω.1 = 0 :=
        gainDerivCut_eq_zero (lt_of_lt_of_le one_pos (gainDeriv_one_le_bracket w.2)) (not_le.mp hω).le
      have : G ω = 0 := by simp [hG, hz]
      rw [this, map_zero, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hle := (eNorm_integral_le_lintegral_eNorm (μ := collisionMeasure) (fun ω => Lc (G ω))).trans
    ((lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
  have hle2 := hle.trans (mul_le_mul' le_rfl (hWW t htS x₀ w.2))
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by have := (Pstar_pos w.2).le; positivity)] at hle2
  refine hle2.trans (le_of_eq ?_)
  ring

end BoltzmannBlowup.Torus
