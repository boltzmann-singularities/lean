module

public import BoltzmannBlowup.Torus.Construction.Slab
public import BoltzmannBlowup.Torus.Conservation.EntropyExchange
public import BoltzmannBlowup.Torus.Conservation.EntropyTransport
public import BoltzmannBlowup.Torus.Conservation.EntropyChain

/-!
# The entropy of the slab solution

The entropy paragraph of §2.5. The nearest lattice point and the sandwich
`eq:sandwich` (2.8) give `|log f| ≤ C V²` for the slab solution
(`slab_log_bound`). Hence the entropy is absolutely convergent, and the chain
rule along characteristics, the invariance of `𝕋³ × ℝ³` under free transport
and the H-theorem for the constant kernel show that `∬ f log f` does not
exceed its initial value (`slab_entropy`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Torus

private theorem entropy_bracket_one (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem entropy_bracket_sq_one (v : Vel) : 1 ≤ bracket v ^ 2 := by
  have := entropy_bracket_one v; nlinarith

private theorem entropy_log_B (v : Vel) :
    -((4 + Real.exp 1) * bracket v ^ 2) ≤ Real.log (B v) := by
  have hV := bracket_pos v
  have hV1 := entropy_bracket_one v
  have hL := profile_log_pos v
  have hdeg : degree κ = 3 := by simp [degree, Kernel.constant]
  unfold B profile
  rw [hdeg, one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hV, Real.log_rpow hL]
  have h1 : Real.log (bracket v) ≤ bracket v - 1 := Real.log_le_sub_one_of_pos hV
  have h2 : Real.log (Real.log (Real.exp 1 + bracket v)) ≤ Real.log (Real.exp 1 + bracket v) - 1 :=
    Real.log_le_sub_one_of_pos hL
  have h3 : Real.log (Real.exp 1 + bracket v) ≤ Real.exp 1 + bracket v - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have he := Real.exp_pos 1
  have hVV : bracket v ≤ bracket v ^ 2 := by nlinarith
  have hV2 : 1 ≤ bracket v ^ 2 := by nlinarith
  have he2 := mul_le_mul_of_nonneg_left hV2 he.le
  nlinarith

private theorem entropy_D_le (v : Vel) : D v ≤ (Real.exp 1 + 1) * bracket v := by
  have hV := bracket_pos v
  have h₁ := entropy_bracket_one v
  have hL : Real.log (Real.exp 1 + bracket v) ≤ (Real.exp 1 + 1) * bracket v := by
    linarith only [Real.log_le_sub_one_of_pos (add_pos (Real.exp_pos 1) hV),
      mul_le_mul_of_nonneg_left h₁ (Real.exp_pos 1).le]
  have hc : (Real.exp 1 + 1) ^ (1 / 24 : ℝ) ≤ Real.exp 1 + 1 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Real.exp_pos 1).le : 1 ≤ Real.exp 1 + 1)
      (by norm_num : (1 / 24 : ℝ) ≤ 1)
  have hp : bracket v ^ (widthExponent κ + 1 / 24) ≤ bracket v := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁
      (by simp only [widthExponent, Kernel.constant]; norm_num : widthExponent κ + 1 / 24 ≤ 1)
  unfold D width
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (profile_log_pos v).le hL (by norm_num : (0 : ℝ) ≤ 1 / 24))
    (Real.rpow_nonneg hV.le (widthExponent κ))).trans ?_
  rw [Real.mul_rpow (by positivity) hV.le, mul_left_comm, ← Real.rpow_add hV]
  exact mul_le_mul hc hp (by positivity) (by positivity)

private theorem entropy_A_le (v : Vel) : A v ≤ (1 + (Real.exp 1 + 1) ^ 2) * bracket v ^ 2 := by
  have h := entropy_D_le v
  have hD := zero_lt_one.trans_le (one_le_D v)
  have h2 : D v ^ 2 ≤ ((Real.exp 1 + 1) * bracket v) ^ 2 := pow_le_pow_left₀ hD.le h 2
  have := entropy_bracket_sq_one v
  unfold A
  nlinarith

private theorem entropy_free_lower {d : ℝ} (hd : 0 < d) (t : ℝ) (x v : Vel) :
    d * B v * Real.exp (-(3 / 4 * A v)) ≤ free d t x v := by
  unfold free
  rw [datum_eq_theta]
  exact mul_le_mul_of_nonneg_left (exp_le_theta (A_pos v) _) (mul_pos hd (B_pos v)).le

/-- `|log f| ≤ C V²` for the slab solution on `[0,2]`, from the nearest
lattice point and the sandwich bounds. -/
theorem slab_log_bound {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 < slabSol d t x v ∧
      |Real.log (slabSol d t x v)| ≤ C * bracket v ^ 2 := by
  obtain ⟨-, -, -, -, hbd⟩ := slabSol_spec hd hds
  obtain ⟨CH, hCH, hH⟩ := H_le
  have hCs := Cs_nonneg
  refine ⟨|Real.log (2 * d * (CH + 1))| + Cs * d + |Real.log d| + (4 + Real.exp 1) +
    (1 + (Real.exp 1 + 1) ^ 2),
    by positivity, fun t ht x v => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hbd t ht x v
  have hfree := entropy_free_lower hd t x v
  have hBp := B_pos v
  have hlow : 0 < Real.exp (-(Cs * d)) * (d * B v * Real.exp (-(3 / 4 * A v))) := by positivity
  have hle : Real.exp (-(Cs * d)) * (d * B v * Real.exp (-(3 / 4 * A v))) ≤ slabSol d t x v :=
    (mul_le_mul_of_nonneg_left hfree (Real.exp_pos _).le).trans h2
  have hpos : 0 < slabSol d t x v := hlow.trans_le hle
  refine ⟨hpos, ?_⟩
  have hV := entropy_bracket_sq_one v
  have hB1 : B v ≤ 1 := profile_le_one κ v
  have hP1 : P v ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (entropy_bracket_one v) (by norm_num [δ])
  have hW : W t x v ≤ CH + 1 := by
    unfold W
    have := hH t x v
    nlinarith
  have hup : slabSol d t x v ≤ 2 * d * (CH + 1) :=
    h1.trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have hlogup : Real.log (slabSol d t x v) ≤ |Real.log (2 * d * (CH + 1))| :=
    (Real.log_le_log hpos hup).trans (le_abs_self _)
  have hloglow := Real.log_le_log hlow hle
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hd.ne' hBp.ne'] at hloglow
  have hB := entropy_log_B v
  have hA := entropy_A_le v
  have hld := neg_abs_le (Real.log d)
  have hk1 := mul_le_mul_of_nonneg_left hV (abs_nonneg (Real.log (2 * d * (CH + 1))))
  have hk2 := mul_le_mul_of_nonneg_left hV (mul_nonneg hCs hd.le)
  have hk3 := mul_le_mul_of_nonneg_left hV (abs_nonneg (Real.log d))
  have hk4 : 0 ≤ (1 + (Real.exp 1 + 1) ^ 2) * bracket v ^ 2 := by positivity
  have ha1 := abs_nonneg (Real.log (2 * d * (CH + 1)))
  have ha2 := abs_nonneg (Real.log d)
  have hCd : 0 ≤ Cs * d := mul_nonneg hCs hd.le
  have hk5 : 0 ≤ (4 + Real.exp 1) * bracket v ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-! ### The entropy inequality -/

/-- The entropy production density `(1 + log f) Q(f,f)` of the slab solution. -/
@[irreducible] private def entropy_ψ (d s : ℝ) (x v : Vel) : ℝ :=
  (1 + Real.log (slabSol d s x v)) * collisionRhs κ (slabSol d) s x v

private theorem entropy_ψ_measurable {d : ℝ} (hb : BorelGas (slabSol d)) :
    Measurable (fun p : ℝ × Vel × Vel => entropy_ψ d p.1 p.2.1 p.2.2) := by
  unfold entropy_ψ collisionRhs
  exact (measurable_const.add hb.log).mul
    ((gain_measurable κ hb hb).sub (hb.mul (loss_measurable κ hb)))

private theorem entropy_slice_periodic {d : ℝ} (hper : Periodic (slabSol d)) (s : ℝ) (x : Vel)
    (k : Lattice) : slabSol d s (x + lat k) = slabSol d s x :=
  funext fun w => hper s x w k

private theorem entropy_ψ_periodic {d : ℝ} (hper : Periodic (slabSol d)) (s : ℝ) (x v : Vel)
    (k : Lattice) : entropy_ψ d s (x + lat k) v = entropy_ψ d s x v := by
  simp only [entropy_ψ, collisionRhs, gain, loss, entropy_slice_periodic hper]

/-- The weighted collision terms of the hypothesis `hE`. -/
@[irreducible] private def entropy_E (d : ℝ) (p : ℝ × Vel × Vel) : ℝ :=
  bracket p.2.2 ^ 2 * (gain κ (slabSol d) (slabSol d) p.1 p.2.1 p.2.2 +
    slabSol d p.1 p.2.1 p.2.2 * loss κ (slabSol d) p.1 p.2.1 p.2.2)

private theorem entropy_E_measurable {d : ℝ} (hb : BorelGas (slabSol d)) : Measurable (entropy_E d) := by
  unfold entropy_E
  refine Measurable.mul ?_ ((gain_measurable κ hb hb).add (hb.mul (loss_measurable κ hb)))
  unfold bracket
  fun_prop

private theorem entropy_E_periodic {d : ℝ} (hper : Periodic (slabSol d)) (s : ℝ) (x v : Vel)
    (k : Lattice) : entropy_E d (s, x + lat k, v) = entropy_E d (s, x, v) := by
  simp only [entropy_E, gain, loss, entropy_slice_periodic hper]

private theorem entropy_ψ_bound {d C : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hlog : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 < slabSol d t x v ∧
      |Real.log (slabSol d t x v)| ≤ C * bracket v ^ 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (x v : Vel) : ‖entropy_ψ d s x v‖ ≤ (1 + C) * entropy_E d (s, x, v) := by
  obtain ⟨-, -, -, -, hbd⟩ := slabSol_spec hd hds
  have hf0 : ∀ u, 0 ≤ slabSol d s x u := fun u => (hbd s hs x u).1
  have hg := gain_nonneg κ v hf0 hf0
  have hl : 0 ≤ loss κ (slabSol d) s x v := by
    rw [loss_kappa]; exact integral_nonneg hf0
  have hfl := mul_nonneg (hf0 v) hl
  obtain ⟨-, hlv⟩ := hlog s hs x v
  have hV : 1 ≤ bracket v ^ 2 := entropy_bracket_sq_one v
  have hC : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg (Real.log (slabSol d s x v))]
  have h1 : |1 + Real.log (slabSol d s x v)| ≤ (1 + C) * bracket v ^ 2 := by
    have := abs_add_le 1 (Real.log (slabSol d s x v))
    rw [abs_one] at this
    nlinarith
  have h2 : |collisionRhs κ (slabSol d) s x v| ≤
      gain κ (slabSol d) (slabSol d) s x v + slabSol d s x v * loss κ (slabSol d) s x v := by
    unfold collisionRhs
    rw [abs_le]; constructor <;> linarith
  rw [Real.norm_eq_abs, entropy_ψ, abs_mul]
  calc _ ≤ (1 + C) * bracket v ^ 2 * (gain κ (slabSol d) (slabSol d) s x v +
        slabSol d s x v * loss κ (slabSol d) s x v) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by simp only [entropy_E]; ring

/-- The entropy of the slab solution is absolutely convergent and does not
exceed its initial value on `[0,2]`. -/
theorem slab_entropy {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hE : Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (gain κ (slabSol d) (slabSol d) p.1 p.2.1 p.2.2 +
        slabSol d p.1 p.2.1 p.2.2 * loss κ (slabSol d) p.1 p.2.1 p.2.2))
      ((volume.restrict (Icc 0 2)).prod phase))
    (hV : ∀ t ∈ Icc (0 : ℝ) 2,
      Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * slabSol d t z.1 z.2) phase) :
    ∀ t ∈ Icc (0 : ℝ) 2,
      Integrable (fun z : Vel × Vel => slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2)) phase ∧
      ∫ z, slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2) ∂phase ≤
        ∫ z, datum d z.1 z.2 * Real.log (datum d z.1 z.2) ∂phase := by
  obtain ⟨hb, -, -, hper, hbd⟩ := slabSol_spec hd hds
  obtain ⟨C, hC0, hlog⟩ := slab_log_bound hd hds
  have hE' : Integrable (entropy_E d) ((volume.restrict (Icc 0 2)).prod phase) := by
    unfold entropy_E; exact hE
  have hfm (s : ℝ) : Measurable (fun z : Vel × Vel => slabSol d s z.1 z.2) :=
    hb.comp (measurable_const.prodMk measurable_id)
  have hent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : Integrable
      (fun z : Vel × Vel => slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2)) phase := by
    refine ((hV t ht).const_mul C).mono' ((hfm t).mul (hfm t).log).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    obtain ⟨hp, hl⟩ := hlog t ht z.1 z.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    calc slabSol d t z.1 z.2 * |Real.log (slabSol d t z.1 z.2)| ≤
          slabSol d t z.1 z.2 * (C * bracket z.2 ^ 2) := mul_le_mul_of_nonneg_left hl hp.le
      _ = C * (bracket z.2 ^ 2 * slabSol d t z.1 z.2) := by ring
  have hf0 (x v : Vel) : slabSol d 0 x v = datum d x v := by
    have h := (slabSol_mildLine hd hds (x, v)).equation 0 ⟨le_rfl, by norm_num⟩
    simpa using h
  intro t ht
  refine ⟨hent t ht, ?_⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 2 := Icc_subset_Icc le_rfl ht.2
  -- the chain rule on each characteristic
  have hline (z : Vel × Vel) :
      slabSol d t (z.1 + t • z.2) z.2 * Real.log (slabSol d t (z.1 + t • z.2) z.2) -
        datum d z.1 z.2 * Real.log (datum d z.1 z.2) =
      ∫ s in Icc 0 t, entropy_ψ d s (z.1 + s • z.2) z.2 := by
    have ML := slabSol_mildLine hd hds z
    have hr : IntegrableOn (fun s => collisionRhs κ (slabSol d) s (z.1 + s • z.2) z.2) (Icc 0 t) :=
      (ML.gain_time.sub ML.loss_time).mono_set hsub
    have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : slabSol d s (z.1 + s • z.2) z.2 =
        datum d z.1 z.2 + ∫ τ in Icc 0 s, collisionRhs κ (slabSol d) τ (z.1 + τ • z.2) z.2 :=
      ML.equation s (hsub hs)
    have hm : 0 < Real.exp (-(Cs * d)) * datum d z.1 z.2 :=
      mul_pos (Real.exp_pos _) (datum_pos hd _ _)
    have hpos : ∀ s ∈ Icc (0 : ℝ) t, Real.exp (-(Cs * d)) * datum d z.1 z.2 ≤
        datum d z.1 z.2 + ∫ τ in Icc 0 s, collisionRhs κ (slabSol d) τ (z.1 + τ • z.2) z.2 := by
      intro s hs
      rw [← heq s hs]
      have := (hbd s (hsub hs) (z.1 + s • z.2) z.2).2.2.1
      simpa [free] using this
    have hc := entropy_chain ht.1 hr hm hpos
    rw [← heq t ⟨ht.1, le_rfl⟩] at hc
    rw [hc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [entropy_ψ]
    rw [← heq s hs]
  -- integration over phase space
  have hφm : Measurable (fun z : Vel × Vel =>
      slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2)) := (hfm t).mul (hfm t).log
  have hφper : ∀ x v (k : Lattice), (fun z : Vel × Vel =>
      slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2)) (x + lat k, v) =
      (fun z : Vel × Vel => slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2)) (x, v) :=
    fun x v k => by simp only [hper t x v k]
  have hFz := (entropy_shear_integrable t hφm hφper).mpr (hent t ht)
  have hFeq := entropy_shear_integral t hφm hφper
  have hD : Integrable (fun z : Vel × Vel => datum d z.1 z.2 * Real.log (datum d z.1 z.2)) phase := by
    have := hent 0 ⟨le_rfl, by norm_num⟩
    simpa only [hf0] using this
  have hdiff : ∫ z, slabSol d t z.1 z.2 * Real.log (slabSol d t z.1 z.2) ∂phase -
      ∫ z, datum d z.1 z.2 * Real.log (datum d z.1 z.2) ∂phase =
      ∫ z, (∫ s in Icc 0 t, entropy_ψ d s (z.1 + s • z.2) z.2) ∂phase := by
    rw [← hFeq, ← integral_sub hFz hD]
    exact integral_congr_ae (ae_of_all _ hline)
  suffices hI : ∫ z, (∫ s in Icc 0 t, entropy_ψ d s (z.1 + s • z.2) z.2) ∂phase ≤ 0 by linarith
  -- integrability in time and phase
  let μ2 : Measure (ℝ × Vel × Vel) := (volume.restrict (Icc 0 2)).prod phase
  let μt : Measure (ℝ × Vel × Vel) := (volume.restrict (Icc 0 t)).prod phase
  have hsh : Measurable (fun p : ℝ × Vel × Vel => (p.1, p.2.1 + p.1 • p.2.2, p.2.2)) := by
    fun_prop
  let Esh : ℝ × Vel × Vel → ℝ := fun p => entropy_E d (p.1, p.2.1 + p.1 • p.2.2, p.2.2)
  have hEshm : Measurable Esh := (entropy_E_measurable hb).comp hsh
  have hEsh : Integrable Esh μ2 := by
    refine ⟨hEshm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∫⁻ p, ‖Esh p‖ₑ ∂μ2 = ∫⁻ p, ‖entropy_E d p‖ₑ ∂μ2 := by
      rw [lintegral_prod _ hEshm.eNorm.aemeasurable,
        lintegral_prod _ (entropy_E_measurable hb).eNorm.aemeasurable]
      refine lintegral_congr fun s => ?_
      exact entropy_shear_lintegral s (g := fun z => ‖entropy_E d (s, z)‖ₑ)
        ((entropy_E_measurable hb).comp (measurable_const.prodMk measurable_id)).eNorm
        (fun x v k => by simp only [entropy_E_periodic hper])
    rw [this]
    exact hE'.2
  have hμ : μt ≤ μ2 := Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl
  let Ψ : ℝ × Vel × Vel → ℝ := fun p => entropy_ψ d p.1 (p.2.1 + p.1 • p.2.2) p.2.2
  have hΨm : Measurable Ψ := (entropy_ψ_measurable hb).comp hsh
  have hμt : μt = ((volume : Measure ℝ).prod phase).restrict (Icc 0 t ×ˢ univ) := by
    simp only [μt]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hΨ : Integrable Ψ μt := by
    refine ((hEsh.mono_measure hμ).const_mul (1 + C)).mono' hΨm.aestronglyMeasurable ?_
    rw [hμt]
    exact ae_restrict_of_forall_mem (measurableSet_Icc.prod MeasurableSet.univ) fun p hp =>
      entropy_ψ_bound hd hds hlog (hsub hp.1) _ _
  have hswap : ∫ z, (∫ s in Icc 0 t, entropy_ψ d s (z.1 + s • z.2) z.2) ∂phase =
      ∫ s in Icc 0 t, ∫ z, Ψ (s, z) ∂phase := by
    rw [← integral_prod _ hΨ]
    exact (integral_prod_symm _ hΨ).symm
  rw [hswap]
  refine integral_nonpos_of_ae ?_
  have hEs := ae_restrict_of_ae_restrict_of_subset hsub hE'.prod_right_ae
  filter_upwards [hEs, ae_restrict_mem measurableSet_Icc] with s hEs hs
  have hs2 := hsub hs
  have hψs : Measurable (fun z : Vel × Vel => entropy_ψ d s z.1 z.2) :=
    (entropy_ψ_measurable hb).comp (measurable_const.prodMk measurable_id)
  change ∫ z, entropy_ψ d s (z.1 + s • z.2) z.2 ∂phase ≤ 0
  rw [entropy_shear_integral s (g := fun z : Vel × Vel => entropy_ψ d s z.1 z.2) hψs
    (fun x v k => entropy_ψ_periodic hper s x v k)]
  have hψint : Integrable (fun z : Vel × Vel => entropy_ψ d s z.1 z.2) phase :=
    (hEs.const_mul (1 + C)).mono' hψs.aestronglyMeasurable
      (ae_of_all _ fun z => entropy_ψ_bound hd hds hlog hs2 z.1 z.2)
  rw [integral_prod _ hψint]
  refine integral_nonpos_of_ae ?_
  filter_upwards [(hV s hs2).prod_right_ae] with x hx
  have hH := entropy_H_theorem (h := slabSol d s x) (C := C)
    (hb.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun v => (hlog s hs2 x v).1) (fun v => (hlog s hs2 x v).2) hx
  have hfun : (fun v => entropy_ψ d s x v) = fun v => (1 + Real.log (slabSol d s x v)) *
      ((∫ z, slabSol d s x (postV v z.1 z.2.val) * slabSol d s x (postW v z.1 z.2.val)
        ∂collisionMeasure) - slabSol d s x v * ∫ w, slabSol d s x w) := by
    funext v
    simp only [entropy_ψ, collisionRhs, gain, gainTerm_kappa, loss_kappa]
  change ∫ v, entropy_ψ d s x v ≤ 0
  rw [hfun]
  exact hH

end BoltzmannBlowup.Torus
