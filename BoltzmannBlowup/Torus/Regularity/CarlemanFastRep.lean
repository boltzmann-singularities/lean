module

public import BoltzmannBlowup.Torus.Construction.Carleman

/-!
# Carleman's representation with the faster velocity as variable (§3.2, `eq:carl`)

For the derivative estimate of the distant gain we use Carleman's
representation `eq:carl` (2.5) in variables in which the plane of the slower outgoing
offset does not move with the phase point. For a shift `c` the first outgoing
offset is `ũ - c`, `ũ ∈ ℝ³`, and the plane `(ũ - c)^⊥` is parametrised by the
fixed plane `E₀ = e₃^⊥` through the rotation `R(â, N(ũ - c)) ∘ R(e₃, â)`,
`â = ũ / |ũ|`, where `R(a, b)` is the explicit rotation taking the unit
vector `a` to the unit vector `b`:
`R(a,b) y = y - ⟪a+b,y⟫/(1+⟪a,b⟫) (a+b) + 2⟪a,y⟫ b`.

* `carleman_lintegral_rep`: the representation for non-negative integrands.
* `carleman_integral_rep`: the representation for integrable real integrands.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- Normalisation `w ↦ w / |w|` (zero at zero). -/
def carlemanN (w : Vel) : Vel := ‖w‖⁻¹ • w

/-- The rotation `R(a,b)` taking the unit vector `a` to the unit vector `b`. -/
def carlemanRot (a b y : Vel) : Vel :=
  y - (⟪a + b, y⟫ / (1 + ⟪a, b⟫)) • (a + b) + (2 * ⟪a, y⟫) • b

/-- The third basis vector `e₃`. -/
def carlemanE3 : Vel := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The fixed plane `E₀ = e₃^⊥`. -/
abbrev carlemanE0 : Submodule ℝ Vel := (Submodule.span ℝ {carlemanE3})ᗮ

/-- The slower outgoing offset `R(â, N(ũ - c)) R(e₃, â) s`. -/
def carlemanY (c u s : Vel) : Vel := carlemanRot (carlemanN u) (carlemanN (u - c)) (carlemanRot carlemanE3 (carlemanN u) s)

/-- Carleman's kernel `1/(π ρ √(ρ² + σ²))`. -/
def carlemanJ (ρ σ : ℝ) : ℝ := 1 / (Real.pi * ρ * Real.sqrt (ρ ^ 2 + σ ^ 2))

/-- The full-measure set of `ũ` on which the frame is defined. -/
def carlemanGood (c : Vel) : Set Vel :=
  {u | u ≠ 0} ∩ {u | u ≠ c} ∩ {u | -1 < ⟪carlemanN u, carlemanE3⟫} ∩
    {u | -1 < ⟪carlemanN u, carlemanN (u - c)⟫}

/-- `e₃` is a unit vector. -/
theorem carlemanE3_norm : ‖carlemanE3‖ = 1 := by simp [carlemanE3]

/-- Normalised nonzero vectors are unit vectors. -/
theorem carlemanN_norm {w : Vel} (hw : w ≠ 0) : ‖carlemanN w‖ = 1 := by
  rw [carlemanN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- Normalisation is measurable. -/
theorem carlemanN_measurable : Measurable carlemanN := by
  unfold carlemanN; fun_prop

/-- The rotation formula as a linear map. -/
def carlemanRotL (a b : Vel) : Vel →ₗ[ℝ] Vel where
  toFun := carlemanRot a b
  map_add' y y' := by
    simp only [carlemanRot, inner_add_right, add_div, mul_add, add_smul]
    abel
  map_smul' r y := by
    simp only [carlemanRot, real_inner_smul_right, RingHom.id_apply, smul_sub, smul_add, smul_smul,
      mul_div_assoc]
    congr 2
    ring_nf

/-- The rotation preserves the norm squared. -/
private theorem carlemanRot_inner_self {a b : Vel} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hk : 1 + ⟪a, b⟫ ≠ 0)
    (y : Vel) : ⟪carlemanRot a b y, carlemanRot a b y⟫ = ⟪y, y⟫ := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  simp only [carlemanRot, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, haa, hbb, real_inner_comm a b,
    real_inner_comm a y, real_inner_comm b y]
  field_simp
  ring

/-- The rotation preserves norms. -/
theorem carlemanRot_norm {a b : Vel} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hk : 1 + ⟪a, b⟫ ≠ 0)
    (y : Vel) : ‖carlemanRot a b y‖ = ‖y‖ := by
  have h := carlemanRot_inner_self ha hb hk y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The rotation maps the unit vector `a` to `b`. -/
private theorem carlemanRot_self {a b : Vel} (ha : ‖a‖ = 1) (hk : 1 + ⟪a, b⟫ ≠ 0) :
    carlemanRot a b a = b := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  simp only [carlemanRot, inner_add_left, haa, real_inner_comm a b]
  rw [div_self hk]
  module

/-- The rotation as a linear isometry. -/
def carlemanRotLI (a b : Vel) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hk : 1 + ⟪a, b⟫ ≠ 0) :
    Vel →ₗᵢ[ℝ] Vel :=
  ⟨carlemanRotL a b, fun y => carlemanRot_norm ha hb hk y⟩

/-- The rotation maps vectors orthogonal to `a` to vectors orthogonal to `b`. -/
private theorem carlemanRot_inner_target {a b : Vel} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hk : 1 + ⟪a, b⟫ ≠ 0)
    {y : Vel} (hy : ⟪y, a⟫ = 0) : ⟪carlemanRot a b y, b⟫ = 0 := by
  have h := (carlemanRotLI a b ha hb hk).inner_map_map y a
  change ⟪carlemanRot a b y, carlemanRot a b a⟫ = ⟪y, a⟫ at h
  rw [carlemanRot_self ha hk] at h
  rw [h, hy]

/-! ### The frame of the moving plane -/

/-- Facts about `ũ ∈ carlemanGood c`. -/
theorem carlemanGood_data {c u : Vel} (h : u ∈ carlemanGood c) :
    u ≠ 0 ∧ u ≠ c ∧ ‖carlemanN u‖ = 1 ∧ ‖carlemanN (u - c)‖ = 1 ∧
      1 + ⟪carlemanE3, carlemanN u⟫ ≠ 0 ∧ 1 + ⟪carlemanN u, carlemanN (u - c)⟫ ≠ 0 := by
  obtain ⟨⟨⟨h0, hc⟩, h1⟩, h2⟩ := h
  refine ⟨h0, hc, carlemanN_norm h0, carlemanN_norm (sub_ne_zero.mpr hc), ?_, ?_⟩
  · rw [real_inner_comm]; simp only [mem_ofPred_eq] at h1; linarith
  · simp only [mem_ofPred_eq] at h2; linarith

/-- `Y` preserves the norm. -/
theorem carlemanY_norm {c u : Vel} (h : u ∈ carlemanGood c) (s : Vel) : ‖carlemanY c u s‖ = ‖s‖ := by
  obtain ⟨-, -, ha, hb, h1, h2⟩ := carlemanGood_data h
  rw [carlemanY, carlemanRot_norm ha hb h2, carlemanRot_norm carlemanE3_norm ha h1]

/-- `Y` maps the plane `e₃^⊥` into `(u - c)^⊥`. -/
theorem carlemanY_inner {c u : Vel} (h : u ∈ carlemanGood c) {s : Vel} (hs : ⟪carlemanE3, s⟫ = 0) :
    ⟪u - c, carlemanY c u s⟫ = 0 := by
  obtain ⟨-, hc, ha, hb, h1, h2⟩ := carlemanGood_data h
  have h0 : ⟪carlemanRot carlemanE3 (carlemanN u) s, carlemanN u⟫ = 0 :=
    carlemanRot_inner_target carlemanE3_norm ha h1 (by rw [real_inner_comm]; exact hs)
  have h3 : ⟪carlemanY c u s, carlemanN (u - c)⟫ = 0 := carlemanRot_inner_target ha hb h2 h0
  have hne : ‖u - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc)
  have hu : u - c = ‖u - c‖ • carlemanN (u - c) := by
    rw [carlemanN, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hu, real_inner_smul_left, real_inner_comm, h3, mul_zero]

/-- The parametrisation `E₀ → (ũ - c)^⊥` as a linear isometry. -/
def carlemanFrameLI (c u : Vel) (h : u ∈ carlemanGood c) :
    carlemanE0 →ₗᵢ[ℝ] (Submodule.span ℝ {u - c})ᗮ where
  toLinearMap := LinearMap.codRestrict _
    ((carlemanRotL (carlemanN u) (carlemanN (u - c))).comp
      ((carlemanRotL carlemanE3 (carlemanN u)).comp carlemanE0.subtype))
    (fun s => (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      (carlemanY_inner h ((Submodule.mem_orthogonal_singleton_iff_inner_right).mp s.2)))
  norm_map' s := by
    change ‖carlemanY c u s‖ = ‖s‖
    rw [carlemanY_norm h]; rfl

private theorem carleman_finrank_perp {w : Vel} (hw : w ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {w})ᗮ = 2 := by
  have _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  exact Submodule.finrank_orthogonal_span_singleton hw

/-- The parametrisation `E₀ ≃ (ũ - c)^⊥`. -/
def carlemanFrame (c u : Vel) (h : u ∈ carlemanGood c) :
    carlemanE0 ≃ₗᵢ[ℝ] (Submodule.span ℝ {u - c})ᗮ :=
  (carlemanFrameLI c u h).toLinearIsometryEquiv (by
    rw [carleman_finrank_perp (by simp [carlemanE3] : carlemanE3 ≠ 0),
      carleman_finrank_perp (sub_ne_zero.mpr (carlemanGood_data h).2.1)])

/-- The frame map is `carlemanY`. -/
private theorem carlemanFrame_apply {c u : Vel} (h : u ∈ carlemanGood c) (s : carlemanE0) :
    ((carlemanFrame c u h s : (Submodule.span ℝ {u - c})ᗮ) : Vel) = carlemanY c u s := by
  simp only [carlemanFrame, LinearIsometry.toLinearIsometryEquiv_apply]
  rfl

/-- The plane integral in the fixed parametrisation. -/
private theorem carleman_plane_lintegral {c u : Vel} (h : u ∈ carlemanGood c) {g : Vel → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y : (Submodule.span ℝ {u - c})ᗮ, g y = ∫⁻ s : carlemanE0, g (carlemanY c u s) := by
  have := MeasurePreserving.lintegral_comp (carlemanFrame c u h).measurePreserving
    (show Measurable (fun y : (Submodule.span ℝ {u - c})ᗮ => g y) from
      hg.comp measurable_subtype_coe)
  rw [← this]
  refine lintegral_congr fun s => ?_
  simp only [carlemanFrame_apply]

private theorem carleman_span_ne_top (w : Vel) : Submodule.span ℝ {w} ≠ ⊤ := by
  intro h
  have h1 := finrank_span_le_card (R := ℝ) ({w} : Set Vel)
  rw [h, finrank_top] at h1
  simp [Vel] at h1

/-- The frame is defined almost everywhere. -/
theorem carlemanGood_ae (c : Vel) : ∀ᵐ u ∂(volume : Measure Vel), u ∈ carlemanGood c := by
  have hsub : (carlemanGood c)ᶜ ⊆ (Submodule.span ℝ {carlemanE3} : Set Vel) ∪
      (Submodule.span ℝ {c} : Set Vel) := by
    intro u hu
    by_cases h0 : u = 0
    · left; rw [h0]; exact (Submodule.span ℝ {carlemanE3}).zero_mem
    by_cases hc : u = c
    · right; rw [hc]; exact Submodule.mem_span_singleton_self c
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hu1 : u = ‖u‖ • carlemanN u := by rw [carlemanN, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hN := carlemanN_norm h0
    by_cases h1 : -1 < ⟪carlemanN u, carlemanE3⟫
    · have h2 : ¬ -1 < ⟪carlemanN u, carlemanN (u - c)⟫ := fun h2 => hu ⟨⟨⟨h0, hc⟩, h1⟩, h2⟩
      right
      have hN' := carlemanN_norm (sub_ne_zero.mpr hc)
      have hsum : carlemanN u + carlemanN (u - c) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖), norm_add_sq_real, hN, hN']
        have hle := real_inner_le_norm (carlemanN u) (carlemanN (u - c))
        have hge := neg_le_of_abs_le (abs_real_inner_le_norm (carlemanN u) (carlemanN (u - c)))
        rw [hN, hN'] at hle hge
        nlinarith
      have hm : ‖u - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc)
      rw [carlemanN, carlemanN] at hsum
      refine Submodule.mem_span_singleton.mpr ⟨‖u - c‖⁻¹ / (‖u‖⁻¹ + ‖u - c‖⁻¹), ?_⟩
      have hpos : 0 < ‖u‖⁻¹ + ‖u - c‖⁻¹ := by positivity
      have : (‖u‖⁻¹ + ‖u - c‖⁻¹) • u = ‖u - c‖⁻¹ • c := by
        rw [add_smul]
        have := congrArg (fun w => w + ‖u - c‖⁻¹ • c) hsum
        simp only [smul_sub, zero_add] at this
        rw [← this]; abel
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ hpos.ne',
        one_smul]
    · left
      have hsum : carlemanN u + carlemanE3 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖), norm_add_sq_real, hN, carlemanE3_norm]
        have hge := neg_le_of_abs_le (abs_real_inner_le_norm (carlemanN u) carlemanE3)
        rw [hN, carlemanE3_norm] at hge
        push Not at h1
        nlinarith
      refine Submodule.mem_span_singleton.mpr ⟨-‖u‖, ?_⟩
      have hNe : carlemanN u = -carlemanE3 := eq_neg_of_add_eq_zero_left hsum
      rw [neg_smul, ← smul_neg, ← hNe]
      exact hu1.symm
  have hnull : volume ((Submodule.span ℝ {carlemanE3} : Set Vel) ∪
      (Submodule.span ℝ {c} : Set Vel)) = 0 :=
    measure_union_null (Measure.addHaar_submodule _ _ (carleman_span_ne_top _))
      (Measure.addHaar_submodule _ _ (carleman_span_ne_top _))
  exact measure_mono_null hsub hnull

/-- The good set is measurable. -/
private theorem carlemanGood_measurable (c : Vel) : MeasurableSet (carlemanGood c) := by
  have hN := carlemanN_measurable
  have h1 : Measurable (fun u => ⟪carlemanN u, carlemanE3⟫) := by fun_prop
  have h2 : Measurable (fun u => ⟪carlemanN u, carlemanN (u - c)⟫) := by fun_prop
  exact (((measurableSet_singleton 0).compl.inter (measurableSet_singleton c).compl).inter
    (measurableSet_lt measurable_const h1)).inter (measurableSet_lt measurable_const h2)

/-- `Y` is measurable. -/
private theorem carlemanY_measurable (c : Vel) : Measurable (fun p : Vel × Vel => carlemanY c p.1 p.2) := by
  have hN := carlemanN_measurable
  unfold carlemanY carlemanRot
  fun_prop

/-- The Carleman Jacobian is nonnegative. -/
theorem carlemanJ_nonneg (ρ σ : ℝ) (hρ : 0 ≤ ρ) : 0 ≤ carlemanJ ρ σ := by
  unfold carlemanJ; positivity

/-- The Carleman Jacobian is measurable. -/
private theorem carlemanJ_measurable (c : Vel) :
    Measurable (fun ω : Vel × carlemanE0 => carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖) := by
  unfold carlemanJ; fun_prop

private theorem carleman_arg_measurable (v c : Vel) :
    Measurable (fun ω : Vel × carlemanE0 => (v + (ω.1 - c), v + carlemanY c ω.1 ω.2)) := by
  have h1 : Measurable (fun ω : Vel × carlemanE0 => carlemanY c ω.1 ω.2) :=
    (carlemanY_measurable c).comp (f := fun ω : Vel × carlemanE0 => (ω.1, (ω.2 : Vel))) (by fun_prop)
  fun_prop

open scoped Classical in
/-- Carleman's representation in the variables `(ũ, s) ∈ ℝ³ × E₀`, for
non-negative integrands. -/
theorem carleman_lintegral_rep (v c : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure =
      ∫⁻ ω : Vel × carlemanE0, (if ω.1 ∈ carlemanGood c then
        ENNReal.ofReal (carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖) *
          F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2) else 0) := by
  have hmeas : Measurable (fun ω : Vel × carlemanE0 => if ω.1 ∈ carlemanGood c then
      ENNReal.ofReal (carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖) *
        F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2) else 0) := by
    refine Measurable.ite ((carlemanGood_measurable c).preimage measurable_fst) ?_ measurable_const
    exact (ENNReal.measurable_ofReal.comp (carlemanJ_measurable c)).mul
      (hF.comp (carleman_arg_measurable v c))
  rw [carleman v hF]
  have hsh := lintegral_sub_right_eq_self (μ := (volume : Measure Vel))
    (fun z => ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
      ∫⁻ y : (Submodule.span ℝ {z})ᗮ,
        F (v + z) (v + y) / ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) c
  rw [← hsh, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr_ae ((carlemanGood_ae c).mono fun u hu => ?_)
  simp only [hu, ite_true]
  have hFy : Measurable (fun y : Vel => F (v + (u - c)) (v + y) /
      ENNReal.ofReal (Real.sqrt (‖u - c‖ ^ 2 + ‖y‖ ^ 2))) := by
    refine Measurable.div ?_ (ENNReal.measurable_ofReal.comp (by fun_prop))
    exact hF.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  rw [carleman_plane_lintegral hu hFy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [carlemanY_norm hu]
  have ha : 0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (carlemanGood_data hu).2.1)
  have hb : 0 < Real.sqrt (‖u - c‖ ^ 2 + ‖(s : Vel)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hb, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold carlemanJ
  field_simp

open scoped Classical in
private theorem carleman_hpos (v c : Vel) {F : Vel → Vel → ℝ} (hF : Measurable (Function.uncurry F))
    (H : ℝ → ℝ) (hH : Measurable H) :
    ∫⁻ ω : Vel × carlemanE0, ENNReal.ofReal (if ω.1 ∈ carlemanGood c then
        carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * H (F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2)) else 0) =
      ∫⁻ p, ENNReal.ofReal (H (F (postV v p.1 p.2.val) (postW v p.1 p.2.val)))
        ∂collisionMeasure := by
  rw [carleman_lintegral_rep v c (F := fun a b => ENNReal.ofReal (H (F a b)))
    (ENNReal.measurable_ofReal.comp (hH.comp hF))]
  refine lintegral_congr fun ω => ?_
  split_ifs
  · rw [ENNReal.ofReal_mul (carlemanJ_nonneg _ _ (norm_nonneg _))]
  · simp

open scoped Classical in
/-- The integrand of Carleman's representation in the variables `(ũ, s)` is
integrable when the collision integrand is. -/
theorem carleman_integrable_rep (v c : Vel) {F : Vel → Vel → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hi : Integrable (fun p : CollisionSpace => F (postV v p.1 p.2.val) (postW v p.1 p.2.val))
      collisionMeasure) :
    Integrable (fun ω : Vel × carlemanE0 => if ω.1 ∈ carlemanGood c then
        carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2) else 0) := by
  refine ⟨?_, ?_⟩
  · refine (Measurable.ite ((carlemanGood_measurable c).preimage measurable_fst) ?_
      measurable_const).aestronglyMeasurable
    exact (carlemanJ_measurable c).mul (hF.comp (carleman_arg_measurable v c))
  have h1 := carleman_hpos v c hF (fun x => |x|) continuous_abs.measurable
  have h2 : ∀ ω : Vel × carlemanE0, ‖(if ω.1 ∈ carlemanGood c then
      carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2) else 0)‖ₑ =
      ENNReal.ofReal (if ω.1 ∈ carlemanGood c then
        carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * |F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2)| else 0) := by
    intro ω
    rw [Real.eNorm_eq_ofReal_abs]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (carlemanJ_nonneg _ _ (norm_nonneg _))]
    · simp
  unfold HasFiniteIntegral
  simp_rw [h2]
  rw [h1]
  have := hi.2
  unfold HasFiniteIntegral at this
  simpa [Real.eNorm_eq_ofReal_abs] using this

open scoped Classical in
/-- Carleman's representation in the variables `(ũ, s) ∈ ℝ³ × E₀`, for
integrable real integrands. -/
theorem carleman_integral_rep (v c : Vel) {F : Vel → Vel → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hi : Integrable (fun p : CollisionSpace => F (postV v p.1 p.2.val) (postW v p.1 p.2.val))
      collisionMeasure) :
    ∫ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure =
      ∫ ω : Vel × carlemanE0, (if ω.1 ∈ carlemanGood c then
        carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2) else 0) := by
  have hGi := carleman_integrable_rep v c hF hi
  set G : Vel × carlemanE0 → ℝ := fun ω => if ω.1 ∈ carlemanGood c then
    carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖ * F (v + (ω.1 - c)) (v + carlemanY c ω.1 ω.2) else 0 with hG
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGi]
  have e1 : ∫⁻ ω, ENNReal.ofReal (G ω) =
      ∫⁻ p, ENNReal.ofReal (F (postV v p.1 p.2.val) (postW v p.1 p.2.val)) ∂collisionMeasure :=
    carleman_hpos v c hF id measurable_id
  have e2 : ∫⁻ ω, ENNReal.ofReal (-G ω) =
      ∫⁻ p, ENNReal.ofReal (-F (postV v p.1 p.2.val) (postW v p.1 p.2.val)) ∂collisionMeasure := by
    rw [← carleman_hpos v c hF (fun x => -x) measurable_neg]
    refine lintegral_congr fun ω => ?_
    simp only [hG]
    split_ifs <;> simp
  rw [e1, e2]

end BoltzmannBlowup.Torus
