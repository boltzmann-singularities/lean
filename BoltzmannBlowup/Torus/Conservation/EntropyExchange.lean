module

public import BoltzmannBlowup.Conservation.Exchange
public import BoltzmannBlowup.Collision.GainSymmetry

/-!
# The pre/post-collisional exchange and the H-theorem

The symmetrisation in the entropy paragraph of §2.5. The map
`(v, w, σ) ↦ (v', w', (v - w)/|v - w|)` is a measure-preserving involution of
`ℝ³ × ℝ³ × 𝕊²` (with the normalised angular measure of `eq:boltz`). In
centre-of-mass coordinates it exchanges the incoming and outgoing relative
directions at fixed centre and relative speed. Together with the swap of the
two velocities it gives the entropy inequality
`∫ (1 + log h) Q(h,h) dv ≤ 0` for the constant kernel (`entropy_H_theorem`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The unit sphere of velocity space. -/
local notation "𝕊" => Metric.sphere (0 : Vel) 1

/-- The direction of `r`, or `σ` if `r = 0`. -/
def entropyDirV (r : Vel) (σ : 𝕊) : Vel := if r = 0 then σ.val else ‖r‖⁻¹ • r

/-- `entropyDirV` is a unit vector. -/
theorem entropy_dirV_mem (r : Vel) (σ : 𝕊) : entropyDirV r σ ∈ 𝕊 := by
  unfold entropyDirV
  split_ifs with h
  · exact σ.2
  · rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The direction of `r` as a point of the sphere (`σ` if `r = 0`). -/
def entropyDir (r : Vel) (σ : 𝕊) : 𝕊 := ⟨entropyDirV r σ, entropy_dirV_mem r σ⟩

/-- Measurability of `entropyDir`. -/
private theorem entropy_dir_measurable : Measurable (fun p : Vel × 𝕊 => entropyDir p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  unfold entropyDirV
  exact Measurable.ite ((measurableSet_singleton (0 : Vel)).preimage measurable_fst)
    (by fun_prop) (by fun_prop)

private theorem sphere_norm (σ : 𝕊) : ‖σ.val‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using σ.property

private theorem entropy_dir_smul {ρ : ℝ} (hρ : 0 < ρ) (ω σ : 𝕊) : entropyDir (ρ • ω.val) σ = ω := by
  apply Subtype.ext
  have hne : ρ • ω.val ≠ 0 := smul_ne_zero hρ.ne' (by
    intro h; have := sphere_norm ω; rw [h, norm_zero] at this; exact zero_ne_one this)
  simp only [entropyDir, entropyDirV, hne, ite_false, norm_smul, sphere_norm, mul_one,
    Real.norm_of_nonneg hρ.le, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- The radial exchange `(r, σ) ↦ (|r| σ, r/|r|)`. -/
private def entropy_radial (p : Vel × 𝕊) : Vel × 𝕊 := (‖p.1‖ • p.2.val, entropyDir p.1 p.2)

/-- Measurability of `entropy_radial`. -/
private theorem entropy_radial_measurable : Measurable entropy_radial :=
  (by fun_prop : Measurable (fun p : Vel × 𝕊 => ‖p.1‖ • p.2.val)).prodMk entropy_dir_measurable

private theorem scattering_eq :
    scattering = (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure Vel).toSphere := rfl

/-- Exchanging the incoming and outgoing relative directions preserves
`dr dσ`. -/
private theorem entropy_radial_preserving :
    MeasurePreserving entropy_radial (volume.prod scattering) (volume.prod scattering) := by
  refine ⟨entropy_radial_measurable, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply entropy_radial_measurable hE]
  have hE' := entropy_radial_measurable hE
  rw [← lintegral_indicator_one hE', ← lintegral_indicator_one hE,
    lintegral_prod _ ((measurable_one.indicator hE').aemeasurable),
    lintegral_prod _ ((measurable_one.indicator hE).aemeasurable)]
  have m1 : Measurable (fun p : Vel × 𝕊 => (entropy_radial ⁻¹' E).indicator (1 : Vel × 𝕊 → ℝ≥0∞) p) :=
    measurable_one.indicator hE'
  have m2 : Measurable (fun p : Vel × 𝕊 => E.indicator (1 : Vel × 𝕊 → ℝ≥0∞) p) :=
    measurable_one.indicator hE
  rw [velocity_lintegral_polar (m1.lintegral_prod_right' (ν := scattering)),
    velocity_lintegral_polar (m2.lintegral_prod_right' (ν := scattering))]
  refine lintegral_congr fun ρ => ?_
  have hρ : 0 < ρ.val := ρ.property
  have hrad (ω σ : 𝕊) : entropy_radial (ρ.val • ω.val, σ) = (ρ.val • σ.val, ω) := by
    simp only [entropy_radial, entropy_dir_smul hρ, norm_smul, sphere_norm, mul_one,
      Real.norm_of_nonneg hρ.le]
  let g : 𝕊 × 𝕊 → ℝ≥0∞ := fun q => E.indicator (1 : Vel × 𝕊 → ℝ≥0∞) (ρ.val • q.1.val, q.2)
  have hg : Measurable g := m2.comp (by fun_prop)
  have hl : ∀ ω σ : 𝕊, (entropy_radial ⁻¹' E).indicator (1 : Vel × 𝕊 → ℝ≥0∞) (ρ.val • ω.val, σ) =
      g (σ, ω) := by
    intro ω σ
    classical
    simp only [g, Set.indicator_apply, Set.mem_preimage, hrad, Pi.one_apply]
  simp only [hl]
  change ∫⁻ ω, ∫⁻ σ, g (σ, ω) ∂scattering ∂(volume : Measure Vel).toSphere =
    ∫⁻ ω, ∫⁻ σ, g (ω, σ) ∂scattering ∂(volume : Measure Vel).toSphere
  rw [scattering_eq]
  simp only [lintegral_smul_measure, smul_eq_mul]
  have h1 : Measurable (fun ω : 𝕊 => ∫⁻ σ, g (σ, ω) ∂(volume : Measure Vel).toSphere) :=
    (hg.comp measurable_swap).lintegral_prod_right'
  have h2 : Measurable (fun ω : 𝕊 => ∫⁻ σ, g (ω, σ) ∂(volume : Measure Vel).toSphere) :=
    hg.lintegral_prod_right'
  rw [lintegral_const_mul _ h1, lintegral_const_mul _ h2]
  congr 1
  exact lintegral_lintegral_swap (hg.comp measurable_swap).aemeasurable

/-! ### The collision exchange on velocity pairs -/

/-- The measure `dv dw dσ` on velocity pairs and scattering directions. -/
abbrev entropyμ : Measure ((Vel × Vel) × 𝕊) := (volume.prod volume).prod scattering

/-- The exchange of pre- and post-collisional pairs, `(v, w, σ) ↦ (v', w', (v-w)/|v-w|)`. -/
def entropyT (p : (Vel × Vel) × 𝕊) : (Vel × Vel) × 𝕊 :=
  ((postV p.1.1 p.1.2 p.2.val, postW p.1.1 p.1.2 p.2.val), entropyDir (p.1.1 - p.1.2) p.2)

/-- Measurability of `entropyT`. -/
private theorem entropy_T_measurable : Measurable entropyT := by
  refine Measurable.prodMk ?_ (entropy_dir_measurable.comp
    ((measurable_fst.fst.sub measurable_fst.snd).prodMk measurable_snd))
  unfold postV postW
  fun_prop

private theorem entropy_dir_zero (σ : 𝕊) : entropyDir 0 σ = σ := by
  apply Subtype.ext
  simp [entropyDir, entropyDirV]

/-- `entropyT` is an involution. -/
private theorem entropy_T_invol (p : (Vel × Vel) × 𝕊) : entropyT (entropyT p) = p := by
  obtain ⟨⟨v, w⟩, σ⟩ := p
  have hσ := sphere_norm σ
  by_cases h : v = w
  · subst h
    have hv : postV v v σ.val = v := by
      unfold postV; rw [sub_self, norm_zero, zero_smul, add_zero]; module
    have hw : postW v v σ.val = v := by
      unfold postW; rw [sub_self, norm_zero, zero_smul, sub_zero]; module
    have h1 : entropyT ((v, v), σ) = ((v, v), σ) := by
      simp only [entropyT, hv, hw, sub_self, entropy_dir_zero]
    rw [h1, h1]
  · have hn : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hrel : postV v w σ.val - postW v w σ.val = ‖v - w‖ • σ.val := by
      unfold postV postW; module
    have hsum := collision_momentum v w σ.val
    have hd : (entropyDir (v - w) σ).val = ‖v - w‖⁻¹ • (v - w) := by
      simp [entropyDir, entropyDirV, sub_ne_zero.mpr h]
    have hnorm : ‖‖v - w‖ • σ.val‖ = ‖v - w‖ := by rw [norm_smul, hσ, mul_one, norm_norm]
    simp only [entropyT]
    rw [hrel, entropy_dir_smul hn]
    generalize hv' : postV v w σ.val = v' at *
    generalize hw' : postW v w σ.val = w' at *
    generalize he : entropyDir (v - w) σ = e at *
    have he' : e.val = ‖v - w‖⁻¹ • (v - w) := hd
    have k1 : postV v' w' e.val = v := by
      unfold postV
      rw [hrel, hnorm, he', hsum, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]; module
    have k2 : postW v' w' e.val = w := by
      unfold postW
      rw [hrel, hnorm, he', hsum, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]; module
    rw [k1, k2]

/-- `entropyT` as a measurable equivalence. -/
private def entropy_Te : ((Vel × Vel) × 𝕊) ≃ᵐ ((Vel × Vel) × 𝕊) where
  toFun := entropyT
  invFun := entropyT
  left_inv := entropy_T_invol
  right_inv := entropy_T_invol
  measurable_toFun := entropy_T_measurable
  measurable_invFun := entropy_T_measurable

private def entropy_centre (p : Vel × Vel) : Vel × Vel :=
  (p.1 + (1 / 2 : ℝ) • p.2, p.1 + (1 / 2 : ℝ) • p.2 - p.2)

private theorem entropy_centre_preserving :
    MeasurePreserving entropy_centre (volume.prod volume) (volume.prod volume) := by
  have h := (MeasurePreserving.id (volume : Measure Vel)).skew_product
    (μc := (volume : Measure Vel)) (μd := volume) (g := fun v r => v - r)
    (measurable_fst.sub measurable_snd)
    (ae_of_all _ (Measure.map_sub_left_eq_self (volume : Measure Vel)))
  exact h.comp (measurePreserving_flight_shear (1 / 2))

/-- The collision exchange preserves `dv dw dσ`. -/
theorem entropy_T_preserving : MeasurePreserving entropyT entropyμ entropyμ := by
  let Φ : (Vel × Vel) × 𝕊 → (Vel × Vel) × 𝕊 := Prod.map entropy_centre id
  have hΦ : MeasurePreserving Φ entropyμ entropyμ :=
    entropy_centre_preserving.prod (MeasurePreserving.id scattering)
  let Ψ : (Vel × Vel) × 𝕊 → (Vel × Vel) × 𝕊 := fun p => ((p.1.1, ‖p.1.2‖ • p.2.val), entropyDir p.1.2 p.2)
  have hΨ : MeasurePreserving Ψ entropyμ entropyμ := by
    have h1 := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
    have h2 := ((MeasurePreserving.id (volume : Measure Vel)).prod entropy_radial_preserving).comp h1
    exact (MeasurePreserving.symm _ h1).comp h2
  have hcomm : entropyT ∘ Φ = Φ ∘ Ψ := by
    funext p
    obtain ⟨⟨c, r⟩, σ⟩ := p
    have hr : c + (1 / 2 : ℝ) • r - (c + (1 / 2 : ℝ) • r - r) = r := by abel
    simp only [Function.comp, Φ, Ψ, Prod.map, entropyT, entropy_centre, id, hr]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · unfold postV; rw [hr]; module
    · unfold postW; rw [hr]; module
  refine ⟨entropy_T_measurable, ?_⟩
  calc Measure.map entropyT entropyμ = Measure.map entropyT (Measure.map Φ entropyμ) := by rw [hΦ.map_eq]
    _ = Measure.map (entropyT ∘ Φ) entropyμ := Measure.map_map entropy_T_measurable hΦ.measurable
    _ = Measure.map (Φ ∘ Ψ) entropyμ := by rw [hcomm]
    _ = Measure.map Φ (Measure.map Ψ entropyμ) := (Measure.map_map hΦ.measurable hΨ.measurable).symm
    _ = entropyμ := by rw [hΨ.map_eq, hΦ.map_eq]

/-- The swap `(v, w, σ) ↦ (w, v, -σ)`. -/
private def entropy_Se : ((Vel × Vel) × 𝕊) ≃ᵐ ((Vel × Vel) × 𝕊) :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
    { toEquiv := Equiv.neg 𝕊
      measurable_toFun := continuous_neg.measurable
      measurable_invFun := continuous_neg.measurable }

/-- The swap preserves `dv dw dσ`. -/
private theorem entropy_Se_preserving : MeasurePreserving entropy_Se entropyμ entropyμ :=
  (Measure.measurePreserving_swap).prod measurePreserving_scattering_neg

private theorem entropy_T_Se (p : (Vel × Vel) × 𝕊) : (entropyT (entropy_Se p)).1.1 = (entropyT p).1.2 := by
  obtain ⟨⟨v, w⟩, σ⟩ := p
  change postV w v (-σ).val = postW v w σ.val
  unfold postV postW
  rw [norm_sub_rev, coe_neg_sphere]
  module

/-! ### The H-theorem for the constant kernel -/

private theorem entropy_bracket_post (v w : Vel) (σ : 𝕊) :
    bracket (postV v w σ.val) ^ 2 ≤ bracket v ^ 2 + bracket w ^ 2 ∧
    bracket (postW v w σ.val) ^ 2 ≤ bracket v ^ 2 + bracket w ^ 2 := by
  have h := collision_energy v w σ.val (sphere_norm σ)
  simp only [bracket_sq]
  constructor <;> nlinarith [sq_nonneg ‖postV v w σ.val‖, sq_nonneg ‖postW v w σ.val‖]

private theorem entropy_fst_integrable {g : Vel × Vel → ℝ} (hgm : Measurable g)
    (hg : Integrable g (volume.prod volume)) : Integrable (fun p => g p.1) entropyμ :=
  ((measurePreserving_fst (μ := volume.prod volume) (ν := scattering)).integrable_comp
    hgm.aestronglyMeasurable).mpr hg

private theorem entropy_fst_integral {g : Vel × Vel → ℝ} (hgm : Measurable g) :
    ∫ p, g p.1 ∂entropyμ = ∫ q, g q ∂((volume : Measure Vel).prod (volume : Measure Vel)) := by
  have h := measurePreserving_fst (μ := (volume : Measure Vel).prod (volume : Measure Vel))
    (ν := scattering)
  rw [← integral_map measurable_fst.aemeasurable (by rw [h.map_eq]; exact hgm.aestronglyMeasurable),
    h.map_eq]

private theorem entropy_log_ineq {x y u z : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hz : 0 < z) :
    (Real.log u + Real.log z - Real.log x - Real.log y) * (x * y) ≤ u * z - x * y := by
  have hxy := mul_pos hx hy
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hu hz) hxy)
  rw [Real.log_div (mul_pos hu hz).ne' hxy.ne', Real.log_mul hu.ne' hz.ne',
    Real.log_mul hx.ne' hy.ne'] at h
  have h2 := mul_le_mul_of_nonneg_right h hxy.le
  have h3 : (u * z / (x * y) - 1) * (x * y) = u * z - x * y := by field_simp
  rw [h3] at h2
  linarith

/-- The H-theorem for the constant kernel on one velocity slice: for a
positive slice with `|log h| ≤ C V²` and finite energy,
`∫ (1 + log h) (Q⁺(h,h) - h ρ_h) dv ≤ 0`. -/
theorem entropy_H_theorem {h : Vel → ℝ} {C : ℝ} (hm : Measurable h) (hpos : ∀ v, 0 < h v)
    (hC : ∀ v, |Real.log (h v)| ≤ C * bracket v ^ 2)
    (hi : Integrable (fun v => bracket v ^ 2 * h v)) :
    ∫ v, (1 + Real.log (h v)) * ((∫ z, h (postV v z.1 z.2.val) * h (postW v z.1 z.2.val)
      ∂collisionMeasure) - h v * ∫ w, h w) ≤ 0 := by
  set ψ : Vel → ℝ := fun v => 1 + Real.log (h v) with hψdef
  let a : (Vel × Vel) × 𝕊 → ℝ := fun p => h p.1.1 * h p.1.2
  have hb1 (v : Vel) : 1 ≤ bracket v ^ 2 := by rw [bracket_sq]; nlinarith [sq_nonneg ‖v‖]
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (hC 0)
    by_contra hneg
    push Not at hneg
    nlinarith [hb1 0]
  have hψ (v : Vel) : |ψ v| ≤ (1 + C) * bracket v ^ 2 := by
    have h1 := abs_add_le 1 (Real.log (h v))
    rw [abs_one] at h1
    nlinarith [hC v, hb1 v]
  have hψm : Measurable ψ := measurable_const.add hm.log
  have hh : Integrable h := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_eq_abs, abs_of_pos (hpos v)]
    exact le_mul_of_one_le_left (hpos v).le (hb1 v))
  have hψh : Integrable (fun v => ψ v * h v) :=
    (hi.const_mul (1 + C)).mono' (hψm.mul hm).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos v), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hψ v) (hpos v).le)
  have ham : Measurable a := (hm.comp measurable_fst.fst).mul (hm.comp measurable_fst.snd)
  have hT := entropy_T_preserving
  have hia : Integrable a entropyμ := entropy_fst_integrable (g := fun q => h q.1 * h q.2)
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)) (hh.mul_prod hh)
  have hib : Integrable (fun p => a (entropyT p)) entropyμ :=
    (hT.integrable_comp ham.aestronglyMeasurable).mpr hia
  have hiv : Integrable (fun p => ψ p.1.1 * a p) entropyμ := by
    have := entropy_fst_integrable (g := fun q => ψ q.1 * h q.1 * h q.2)
      (((hψm.comp measurable_fst).mul (hm.comp measurable_fst)).mul (hm.comp measurable_snd))
      (hψh.mul_prod hh)
    exact this.congr (ae_of_all _ fun p => by simp only [a]; ring)
  have hiw : Integrable (fun p => ψ p.1.2 * a p) entropyμ := by
    have := entropy_fst_integrable (g := fun q => h q.1 * (ψ q.2 * h q.2))
      ((hm.comp measurable_fst).mul ((hψm.comp measurable_snd).mul (hm.comp measurable_snd)))
      (hh.mul_prod hψh)
    exact this.congr (ae_of_all _ fun p => by simp only [a]; ring)
  have hdom : Integrable (fun p : (Vel × Vel) × 𝕊 =>
      (1 + C) * (bracket p.1.1 ^ 2 * h p.1.1 * h p.1.2 + h p.1.1 * (bracket p.1.2 ^ 2 * h p.1.2)))
      entropyμ := by
    have := entropy_fst_integrable (g := fun q => (1 + C) * (bracket q.1 ^ 2 * h q.1 * h q.2 +
        h q.1 * (bracket q.2 ^ 2 * h q.2))) (by unfold bracket; fun_prop)
      (((hi.mul_prod hh).add (hh.mul_prod hi)).const_mul (1 + C))
    exact this
  have hpost (p : (Vel × Vel) × 𝕊) (u : Vel)
      (hu : bracket u ^ 2 ≤ bracket p.1.1 ^ 2 + bracket p.1.2 ^ 2) :
      ‖ψ u * a p‖ ≤ (1 + C) * (bracket p.1.1 ^ 2 * h p.1.1 * h p.1.2 +
        h p.1.1 * (bracket p.1.2 ^ 2 * h p.1.2)) := by
    have ha : 0 < a p := mul_pos (hpos _) (hpos _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    calc |ψ u| * a p ≤ (1 + C) * bracket u ^ 2 * a p := mul_le_mul_of_nonneg_right (hψ u) ha.le
      _ ≤ (1 + C) * (bracket p.1.1 ^ 2 + bracket p.1.2 ^ 2) * a p := by
        gcongr
      _ = _ := by simp only [a]; ring
  have hiv' : Integrable (fun p => ψ (entropyT p).1.1 * a p) entropyμ :=
    hdom.mono' ((hψm.comp (measurable_fst.comp (measurable_fst.comp entropy_T_measurable))).mul
      ham).aestronglyMeasurable
      (ae_of_all _ fun p => hpost p _ (entropy_bracket_post p.1.1 p.1.2 p.2).1)
  have hiw' : Integrable (fun p => ψ (entropyT p).1.2 * a p) entropyμ :=
    hdom.mono' ((hψm.comp (measurable_snd.comp (measurable_fst.comp entropy_T_measurable))).mul
      ham).aestronglyMeasurable
      (ae_of_all _ fun p => hpost p _ (entropy_bracket_post p.1.1 p.1.2 p.2).2)
  -- the gain term as an integral over `dv dw dσ`
  have hcm : collisionMeasure = volume.prod scattering := rfl
  have hassoc := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  let Φ1 : Vel × CollisionSpace → ℝ := fun q =>
    ψ q.1 * (h (postV q.1 q.2.1 q.2.2.val) * h (postW q.1 q.2.1 q.2.2.val))
  have hTinv : (fun p => ψ p.1.1 * a (entropyT p)) =
      (fun q => ψ (entropyT q).1.1 * a q) ∘ entropyT := by
    funext p; simp only [Function.comp, entropy_T_invol]
  have hibT : Integrable (fun p => ψ p.1.1 * a (entropyT p)) entropyμ := by
    rw [hTinv]
    exact (hT.integrable_comp hiv'.aestronglyMeasurable).mpr hiv'
  have hΦ1 : Integrable Φ1 (volume.prod collisionMeasure) := by
    rw [hcm, ← hassoc.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact hibT
  have hG (v : Vel) : ∫ z, Φ1 (v, z) ∂collisionMeasure = ψ v *
      ∫ z, h (postV v z.1 z.2.val) * h (postW v z.1 z.2.val) ∂collisionMeasure := by
    simp only [Φ1]
    exact integral_const_mul _ _
  have hI1 : ∫ v, ψ v * ∫ z, h (postV v z.1 z.2.val) * h (postW v z.1 z.2.val)
      ∂collisionMeasure = ∫ p, ψ p.1.1 * a (entropyT p) ∂entropyμ := by
    simp only [← hG]
    rw [← integral_prod _ hΦ1, hcm, ← hassoc.integral_comp' (f := MeasurableEquiv.prodAssoc)]
    rfl
  have hIG : Integrable (fun v => ψ v * ∫ z, h (postV v z.1 z.2.val) * h (postW v z.1 z.2.val)
      ∂collisionMeasure) := by
    simp only [← hG]; exact hΦ1.integral_prod_left
  have hI2 : ∫ v, ψ v * (h v * ∫ w, h w) = ∫ p, ψ p.1.1 * a p ∂entropyμ := by
    rw [entropy_fst_integral (g := fun q => ψ q.1 * (h q.1 * h q.2))
      ((hψm.comp measurable_fst).mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd)))]
    simp only [← mul_assoc]
    rw [integral_prod_mul (fun v => ψ v * h v) h, integral_mul_const]
  -- exchange of pre- and post-collisional pairs
  have hJ1 : ∫ p, ψ p.1.1 * a (entropyT p) ∂entropyμ = ∫ p, ψ (entropyT p).1.1 * a p ∂entropyμ := by
    have := hT.integral_comp' (f := entropy_Te) (fun q => ψ (entropyT q).1.1 * a q)
    simpa only [entropy_Te, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, entropy_T_invol] using this
  -- swap of the two velocities
  have hJ2 : ∫ p, (ψ (entropyT p).1.1 - ψ p.1.1) * a p ∂entropyμ =
      ∫ p, (ψ (entropyT p).1.2 - ψ p.1.2) * a p ∂entropyμ := by
    have := entropy_Se_preserving.integral_comp' (f := entropy_Se)
      (fun p => (ψ (entropyT p).1.1 - ψ p.1.1) * a p)
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [entropy_T_Se]
    obtain ⟨⟨v, w⟩, σ⟩ := p
    change (ψ (entropyT ((v, w), σ)).1.2 - ψ w) * (h w * h v) = (ψ (entropyT ((v, w), σ)).1.2 - ψ w) * (h v * h w)
    ring
  have hsum : ∫ p, (ψ (entropyT p).1.1 - ψ p.1.1) * a p ∂entropyμ +
      ∫ p, (ψ (entropyT p).1.2 - ψ p.1.2) * a p ∂entropyμ ≤ 0 := by
    have hA : Integrable (fun p => (ψ (entropyT p).1.1 - ψ p.1.1) * a p) entropyμ := by
      simp only [sub_mul]; exact hiv'.sub hiv
    have hB : Integrable (fun p => (ψ (entropyT p).1.2 - ψ p.1.2) * a p) entropyμ := by
      simp only [sub_mul]; exact hiw'.sub hiw
    rw [← integral_add hA hB]
    calc _ ≤ ∫ p, (a (entropyT p) - a p) ∂entropyμ := by
          refine integral_mono (hA.add hB) (hib.sub hia) fun p => ?_
          have := entropy_log_ineq (hpos p.1.1) (hpos p.1.2) (hpos (entropyT p).1.1) (hpos (entropyT p).1.2)
          simp only [ψ, a] at this ⊢
          linarith
      _ = 0 := by
          rw [integral_sub hib hia, sub_eq_zero]
          exact hT.integral_comp' (f := entropy_Te) a
  have hmain : ∫ v, ψ v * ((∫ z, h (postV v z.1 z.2.val) * h (postW v z.1 z.2.val)
      ∂collisionMeasure) - h v * ∫ w, h w) =
      ∫ p, (ψ (entropyT p).1.1 - ψ p.1.1) * a p ∂entropyμ := by
    simp only [mul_sub]
    rw [integral_sub hIG (hψh.mul_const _ |>.congr (ae_of_all _ fun v => by ring)), hI1, hI2, hJ1,
      ← integral_sub hiv' hiv]
    simp only [sub_mul]
  change ∫ v, ψ v * _ ≤ 0
  rw [hmain]
  linarith

end BoltzmannBlowup.Torus
