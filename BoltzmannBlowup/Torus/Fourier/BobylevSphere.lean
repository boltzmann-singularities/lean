module

public import BoltzmannBlowup.Torus.Fourier.Phase
public import BoltzmannBlowup.Conservation.Exchange
public import BoltzmannBlowup.Collision.RadialSphere

/-!
# Bobylev's identity in velocity (§4.1, `eq:bob`)

For an integrable velocity slice `u`, the velocity Fourier transform of the
gain `Q⁺(u,u)` with the constant kernel is the spherical average of
`û(η⁺) û(η⁻)`, `η^± = (η ± |η|σ)/2`.

The proof works on `(v, w, σ)` with the measure `dv dw dσ̄`. In centre and
relative coordinates `c = (v+w)/2`, `r = v - w` the outgoing velocities are
`c ± |r|σ/2`. Exchanging `r` with `|r|σ` (`fourierBobylev_radial_swap`, polar
coordinates) and then replacing the spherical average of `e^{-i|r|η·σ/2}`
by that of `e^{-i|η|r·σ/2}` (`fourierBobylev_sphere_inner`, both depend only on
`|r||η|`) turns the phase `e^{-iη·v}` into `e^{-iη⁺·v} e^{-iη⁻·w}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

local notation "𝕊" => Metric.sphere (0 : Vel) 1

/-- The velocity Fourier transform `û(ξ) = ∫ e^{-iξ·v} u(v) dv`. -/
def fourierBobylevV (u : Vel → ℝ) (ξ : Vel) : ℂ := ∫ v, fourierBobylevE ξ v * u v

/-- The collision measure is `dw dσ̄`. -/
private theorem fourierBobylev_collisionMeasure : collisionMeasure = (volume : Measure Vel).prod scattering := rfl

/-- The gain of `|u|` integrated in velocity is `(∫ |u|)²`. -/
theorem fourierBobylev_gain_lintegral {u : Vel → ℝ} (hu : Measurable u) :
    ∫⁻ v, ∫⁻ z, ‖u (postV v z.1 z.2.val)‖ₑ * ‖u (postW v z.1 z.2.val)‖ₑ ∂collisionMeasure =
      (∫⁻ v, ‖u v‖ₑ) ^ 2 := by
  have hF : Measurable (fun p : Vel × Vel => ‖u p.1‖ₑ * ‖u p.2‖ₑ) :=
    (hu.comp measurable_fst).eNorm.mul (hu.comp measurable_snd).eNorm
  have hG : Measurable (fun q : (Vel × Vel) × 𝕊 =>
      ‖u (postV q.1.1 q.1.2 q.2.val)‖ₑ * ‖u (postW q.1.1 q.1.2 q.2.val)‖ₑ) :=
    hF.comp (f := fun q : (Vel × Vel) × 𝕊 =>
      (postV q.1.1 q.1.2 q.2.val, postW q.1.1 q.1.2 q.2.val)) (by unfold postV postW; fun_prop)
  have h1 := lintegral_collision_exchange hF
  rw [lintegral_prod _ (hG.lintegral_prod_right' (ν := scattering)).aemeasurable,
    lintegral_prod_mul (hu.eNorm.aemeasurable) (hu.eNorm.aemeasurable)] at h1
  rw [sq, ← h1, fourierBobylev_collisionMeasure]
  refine lintegral_congr fun v => ?_
  exact lintegral_prod (fun z : Vel × 𝕊 =>
    ‖u (postV v z.1 z.2.val)‖ₑ * ‖u (postW v z.1 z.2.val)‖ₑ)
    (hG.comp (f := fun z : Vel × 𝕊 => ((v, z.1), z.2))
      (by fun_prop)).aemeasurable

/-- Integrability on a product from a bound on the iterated integral of the norm. -/
theorem fourierBobylev_integrable_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℂ} (hf : Measurable f)
    (hb : ∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ∂ν ∂μ < ∞) : Integrable f (μ.prod ν) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rwa [lintegral_prod _ hf.eNorm.aemeasurable]

/-- Spherical averages of a function of `a·σ` depend only on `|a|`. -/
private theorem fourierBobylev_sphere_inner {a b : Vel} (hab : ‖a‖ = ‖b‖) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ σ, G ⟪a, σ.val⟫ ∂scattering = ∫⁻ σ, G ⟪b, σ.val⟫ ∂scattering := by
  have key : ∀ c : Vel, c ≠ 0 → ∫⁻ σ, G ⟪c, σ.val⟫ ∂scattering =
      ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo (-1) 1, G (‖c‖ * t) := fun c hc => by
    have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have he : ‖(‖c‖⁻¹ • c)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rw [← lintegral_scattering_inner he (F := fun t => G (‖c‖ * t))
      (hG.comp (measurable_const.mul measurable_id))]
    refine lintegral_congr fun σ => ?_
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rcases eq_or_ne a 0 with ha | ha
  · have hb : b = 0 := by rw [← norm_eq_zero, ← hab, ha, norm_zero]
    rw [ha, hb]
  · have hb : b ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hab]; exact norm_ne_zero_iff.mpr ha
    rw [key a ha, key b hb, hab]

/-- The surface measure is `4π` times the scattering measure. -/
private theorem fourierBobylev_toSphere_eq :
    (volume : Measure Vel).toSphere = ENNReal.ofReal (4 * Real.pi) • scattering := by
  rw [scattering, smul_smul, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Exchanging a relative velocity `r` with `|r|σ` preserves the integral
of any nonnegative function of the pair. -/
private theorem fourierBobylev_radial_swap {F : Vel × Vel → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, ∫⁻ σ, F (r, ‖r‖ • σ.val) ∂scattering =
      ∫⁻ r, ∫⁻ σ, F (‖r‖ • σ.val, r) ∂scattering := by
  have h1 : Measurable (fun p : Vel × 𝕊 => F (p.1, ‖p.1‖ • p.2.val)) := hF.comp (by fun_prop)
  have h2 : Measurable (fun p : Vel × 𝕊 => F (‖p.1‖ • p.2.val, p.1)) := hF.comp (by fun_prop)
  rw [velocity_lintegral_polar (h1.lintegral_prod_right' (ν := scattering)),
    velocity_lintegral_polar (h2.lintegral_prod_right' (ν := scattering))]
  refine lintegral_congr fun r => ?_
  have hr : 0 < r.val := r.property
  have hω (ω : 𝕊) : ‖r.val • ω.val‖ = r.val := by
    have h : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    rw [norm_smul, h, mul_one, Real.norm_of_nonneg hr.le]
  simp only [hω]
  rw [fourierBobylev_toSphere_eq, lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  exact lintegral_lintegral_swap ((hF.comp (f := fun p : 𝕊 × 𝕊 =>
    (r.val • p.1.val, r.val • p.2.val)) (by fun_prop)).aemeasurable)

/-- Equal pushforwards give equal integrals. -/
private theorem fourierBobylev_integral_map_congr {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {A B : α → X} (hA : Measurable A) (hB : Measurable B)
    (h : ∀ F : X → ℝ≥0∞, Measurable F → ∫⁻ a, F (A a) ∂μ = ∫⁻ a, F (B a) ∂μ)
    {G : X → ℂ} (hG : Measurable G) : ∫ a, G (A a) ∂μ = ∫ a, G (B a) ∂μ := by
  have hmap : μ.map A = μ.map B := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF hA, lintegral_map hF hB]
    exact h F hF
  rw [← integral_map hA.aemeasurable hG.aestronglyMeasurable, hmap,
    integral_map hB.aemeasurable hG.aestronglyMeasurable]

/-- The measure `dv dw dσ̄` on incoming pairs and directions. -/
private abbrev fourierBobylevμ : Measure (Vel × (Vel × 𝕊)) :=
  (volume : Measure Vel).prod ((volume : Measure Vel).prod scattering)

/-- Centre and relative coordinates `(c, r) ↦ (c + r/2, c - r/2)`. -/
private def fourierBobylevCn (q : Vel × (Vel × 𝕊)) : Vel × (Vel × 𝕊) :=
  (q.1 + (1 / 2 : ℝ) • q.2.1, (q.1 + (1 / 2 : ℝ) • q.2.1 - q.2.1, q.2.2))

/-- Centre and relative coordinates preserve `dv dw dσ̄`. -/
private theorem fourierBobylevCn_preserving : MeasurePreserving fourierBobylevCn fourierBobylevμ fourierBobylevμ := by
  have hc : MeasurePreserving (fun p : Vel × Vel =>
      (p.1 + (1 / 2 : ℝ) • p.2, p.1 + (1 / 2 : ℝ) • p.2 - p.2)) (volume.prod volume)
      (volume.prod volume) := by
    have h := (MeasurePreserving.id (volume : Measure Vel)).skew_product
      (μc := (volume : Measure Vel)) (μd := volume) (g := fun v r => v - r)
      (measurable_fst.sub measurable_snd)
      (ae_of_all _ (Measure.map_sub_left_eq_self (volume : Measure Vel)))
    exact h.comp (measurePreserving_flight_shear (1 / 2))
  have h3 := ((measurePreserving_prodAssoc (volume : Measure Vel) volume scattering).comp
    (hc.prod (MeasurePreserving.id scattering))).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc (volume : Measure Vel) volume scattering))
  exact h3

/-- Integrals over `dv dw dσ̄` in centre and relative coordinates. -/
private theorem fourierBobylev_integral_Cn {G : Vel × (Vel × 𝕊) → ℂ} (hG : Measurable G) :
    ∫ q, G q ∂fourierBobylevμ = ∫ q, G (fourierBobylevCn q) ∂fourierBobylevμ := by
  have h := integral_map (μ := fourierBobylevμ) fourierBobylevCn_preserving.measurable.aemeasurable
    (hG.aestronglyMeasurable (μ := fourierBobylevμ.map fourierBobylevCn))
  rw [fourierBobylevCn_preserving.map_eq] at h
  exact h

/-- Parametric form of `fourierBobylev_radial_swap`. -/
private theorem fourierBobylev_radial_param {F : Vel × (Vel × Vel) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1, (q.2.1, ‖q.2.1‖ • q.2.2.val)) ∂fourierBobylevμ =
      ∫⁻ q, F (q.1, (‖q.2.1‖ • q.2.2.val, q.2.1)) ∂fourierBobylevμ := by
  have hA : Measurable (fun q : Vel × (Vel × 𝕊) => F (q.1, (q.2.1, ‖q.2.1‖ • q.2.2.val))) :=
    hF.comp (by fun_prop)
  have hB : Measurable (fun q : Vel × (Vel × 𝕊) => F (q.1, (‖q.2.1‖ • q.2.2.val, q.2.1))) :=
    hF.comp (by fun_prop)
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hB.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hAc : Measurable (fun y : Vel × 𝕊 => F (c, (y.1, ‖y.1‖ • y.2.val))) :=
    hA.comp (f := fun y : Vel × 𝕊 => (c, y)) (by fun_prop)
  have hBc : Measurable (fun y : Vel × 𝕊 => F (c, (‖y.1‖ • y.2.val, y.1))) :=
    hB.comp (f := fun y : Vel × 𝕊 => (c, y)) (by fun_prop)
  dsimp only
  rw [lintegral_prod _ hAc.aemeasurable, lintegral_prod _ hBc.aemeasurable]
  exact fourierBobylev_radial_swap (F := fun p => F (c, p)) (hF.comp (by fun_prop))

/-- Parametric form of `fourierBobylev_sphere_inner`. -/
private theorem fourierBobylev_sphere_param {a b : Vel × Vel → Vel} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ p, ‖a p‖ = ‖b p‖) {F : Vel × (Vel × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1, (q.2.1, ⟪a (q.1, q.2.1), q.2.2.val⟫)) ∂fourierBobylevμ =
      ∫⁻ q, F (q.1, (q.2.1, ⟪b (q.1, q.2.1), q.2.2.val⟫)) ∂fourierBobylevμ := by
  have hq : Measurable (fun q : Vel × (Vel × 𝕊) => (q.1, q.2.1)) := by fun_prop
  have hia : Measurable (fun q : Vel × (Vel × 𝕊) => ⟪a (q.1, q.2.1), q.2.2.val⟫) :=
    (continuous_inner (𝕜 := ℝ) (E := Vel)).measurable.comp
      (f := fun q : Vel × (Vel × 𝕊) => (a (q.1, q.2.1), q.2.2.val))
      ((ha.comp hq).prodMk (by fun_prop))
  have hib : Measurable (fun q : Vel × (Vel × 𝕊) => ⟪b (q.1, q.2.1), q.2.2.val⟫) :=
    (continuous_inner (𝕜 := ℝ) (E := Vel)).measurable.comp
      (f := fun q : Vel × (Vel × 𝕊) => (b (q.1, q.2.1), q.2.2.val))
      ((hb.comp hq).prodMk (by fun_prop))
  have hA : Measurable (fun q : Vel × (Vel × 𝕊) => F (q.1, (q.2.1, ⟪a (q.1, q.2.1), q.2.2.val⟫))) :=
    hF.comp (f := fun q : Vel × (Vel × 𝕊) => (q.1, (q.2.1, ⟪a (q.1, q.2.1), q.2.2.val⟫)))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hia))
  have hB : Measurable (fun q : Vel × (Vel × 𝕊) => F (q.1, (q.2.1, ⟪b (q.1, q.2.1), q.2.2.val⟫))) :=
    hF.comp (f := fun q : Vel × (Vel × 𝕊) => (q.1, (q.2.1, ⟪b (q.1, q.2.1), q.2.2.val⟫)))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hib))
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hB.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hAc : Measurable (fun y : Vel × 𝕊 => F (c, (y.1, ⟪a (c, y.1), y.2.val⟫))) :=
    hA.comp (f := fun y : Vel × 𝕊 => (c, y)) (by fun_prop)
  have hBc : Measurable (fun y : Vel × 𝕊 => F (c, (y.1, ⟪b (c, y.1), y.2.val⟫))) :=
    hB.comp (f := fun y : Vel × 𝕊 => (c, y)) (by fun_prop)
  dsimp only
  rw [lintegral_prod _ hAc.aemeasurable, lintegral_prod _ hBc.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact fourierBobylev_sphere_inner (hab (c, r)) (G := fun t => F (c, (r, t))) (hF.comp (by fun_prop))

/-- The velocity phase has extended norm one. -/
private theorem fourierBobylevE_enorm (ξ v : Vel) : ‖fourierBobylevE ξ v‖ₑ = 1 := by
  rw [← ofReal_norm, norm_fourierBobylevE, ENNReal.ofReal_one]

/-- The outgoing velocities in centre and relative coordinates. -/
private theorem fourierBobylev_post_centre (c r σ : Vel) :
    postV (c + (1 / 2 : ℝ) • r) (c + (1 / 2 : ℝ) • r - r) σ = c + (1 / 2 : ℝ) • (‖r‖ • σ) ∧
      postW (c + (1 / 2 : ℝ) • r) (c + (1 / 2 : ℝ) • r - r) σ = c - (1 / 2 : ℝ) • (‖r‖ • σ) := by
  simp only [postV, postW, sub_sub_cancel]
  constructor <;> module

/-- The gain integrand `e^{-iη·v} u(v') u(w')` on `(v, w, σ)`. -/
private def fourierBobylevF1 (u : Vel → ℝ) (η : Vel) (q : Vel × (Vel × 𝕊)) : ℂ :=
  fourierBobylevE η q.1 * ((u (postV q.1 q.2.1 q.2.2.val) : ℂ) * (u (postW q.1 q.2.1 q.2.2.val) : ℂ))

/-- The integrand in centre coordinates, as a function of `(c, r, y)`. -/
private def fourierBobylevG1 (u : Vel → ℝ) (η : Vel) (p : Vel × (Vel × Vel)) : ℂ :=
  fourierBobylevE η (p.1 + (1 / 2 : ℝ) • p.2.1) *
    ((u (p.1 + (1 / 2 : ℝ) • p.2.2) : ℂ) * (u (p.1 - (1 / 2 : ℝ) • p.2.2) : ℂ))

/-- The integrand after the radial exchange, as a function of `(c, r, t)`. -/
private def fourierBobylevG2 (u : Vel → ℝ) (η : Vel) (p : Vel × (Vel × ℝ)) : ℂ :=
  Complex.exp (-((⟪η, p.1⟫ + p.2.2 : ℝ) : ℂ) * Complex.I) *
    ((u (p.1 + (1 / 2 : ℝ) • p.2.1) : ℂ) * (u (p.1 - (1 / 2 : ℝ) • p.2.1) : ℂ))

/-- The product integrand `e^{-iη⁺·v} u(v) e^{-iη⁻·w} u(w)`. -/
private def fourierBobylevH (u : Vel → ℝ) (η : Vel) (q : Vel × (Vel × 𝕊)) : ℂ :=
  fourierBobylevE (postV η 0 q.2.2.val) q.1 * (u q.1 : ℂ) *
    (fourierBobylevE (postW η 0 q.2.2.val) q.2.1 * (u q.2.1 : ℂ))

/-- Bobylev's identity for the gain of one integrable velocity slice. -/
theorem fourierBobylev_velocity {u : Vel → ℝ} (hu : Measurable u) (hi : Integrable u) (η : Vel) :
    ∫ v, fourierBobylevE η v * ((∫ z, gainTerm κ u u v z ∂collisionMeasure : ℝ) : ℂ) =
      ∫ σ, fourierBobylevV u (postV η 0 σ.val) * fourierBobylevV u (postW η 0 σ.val) ∂scattering := by
  have hU : Measurable (fun v => (u v : ℂ)) := Complex.measurable_ofReal.comp hu
  have hfin : ∫⁻ v, ‖u v‖ₑ < ∞ := hi.2
  -- measurability
  have hF1 : Measurable (fourierBobylevF1 u η) := by
    unfold fourierBobylevF1
    exact (fourierBobylevE_measurable_comp (a := fun _ => η) (b := fun q : Vel × (Vel × 𝕊) => q.1)
      measurable_const measurable_fst).mul
      ((Measurable.comp (g := fun v => (u v : ℂ))
        (f := fun q : Vel × (Vel × 𝕊) => postV q.1 q.2.1 q.2.2.val) hU
        (by unfold postV; fun_prop)).mul
      (Measurable.comp (g := fun v => (u v : ℂ))
        (f := fun q : Vel × (Vel × 𝕊) => postW q.1 q.2.1 q.2.2.val) hU
        (by unfold postW; fun_prop)))
  have hG1 : Measurable (fourierBobylevG1 u η) := by
    unfold fourierBobylevG1
    exact (fourierBobylevE_measurable_comp (a := fun _ => η)
      (b := fun p : Vel × (Vel × Vel) => p.1 + (1 / 2 : ℝ) • p.2.1)
      measurable_const (by fun_prop)).mul
      ((Measurable.comp (g := fun v => (u v : ℂ))
        (f := fun p : Vel × (Vel × Vel) => p.1 + (1 / 2 : ℝ) • p.2.2) hU (by fun_prop)).mul
      (Measurable.comp (g := fun v => (u v : ℂ))
        (f := fun p : Vel × (Vel × Vel) => p.1 - (1 / 2 : ℝ) • p.2.2) hU (by fun_prop)))
  have hG2 : Measurable (fourierBobylevG2 u η) := by
    unfold fourierBobylevG2
    exact (Continuous.measurable (by fun_prop)).mul
      ((Measurable.comp (g := fun v => (u v : ℂ))
        (f := fun p : Vel × (Vel × ℝ) => p.1 + (1 / 2 : ℝ) • p.2.1) hU (by fun_prop)).mul
      (Measurable.comp (g := fun v => (u v : ℂ))
        (f := fun p : Vel × (Vel × ℝ) => p.1 - (1 / 2 : ℝ) • p.2.1) hU (by fun_prop)))
  have hH : Measurable (fourierBobylevH u η) := by
    unfold fourierBobylevH
    exact ((fourierBobylevE_measurable_comp (a := fun q : Vel × (Vel × 𝕊) => postV η 0 q.2.2.val)
      (b := fun q : Vel × (Vel × 𝕊) => q.1) (by unfold postV; fun_prop) measurable_fst).mul
      (Measurable.comp (g := fun v => (u v : ℂ)) (f := fun q : Vel × (Vel × 𝕊) => q.1)
        hU measurable_fst)).mul
      ((fourierBobylevE_measurable_comp (a := fun q : Vel × (Vel × 𝕊) => postW η 0 q.2.2.val)
      (b := fun q : Vel × (Vel × 𝕊) => q.2.1) (by unfold postW; fun_prop) (by fun_prop)).mul
      (Measurable.comp (g := fun v => (u v : ℂ)) (f := fun q : Vel × (Vel × 𝕊) => q.2.1)
        hU (by fun_prop)))
  -- Step 1: the gain as an integral over `(v, w, σ)`
  have hint1 : Integrable (fourierBobylevF1 u η) fourierBobylevμ := by
    refine fourierBobylev_integrable_prod hF1 ?_
    have h := fourierBobylev_gain_lintegral hu
    rw [fourierBobylev_collisionMeasure] at h
    simp only [fourierBobylevF1, eNorm_mul, fourierBobylevE_enorm, one_mul, fourierBobylev_enorm_ofReal]
    rw [h]
    exact ENNReal.pow_lt_top hfin
  have step1 : ∫ v, fourierBobylevE η v * ((∫ z, gainTerm κ u u v z ∂collisionMeasure : ℝ) : ℂ) =
      ∫ q, fourierBobylevF1 u η q ∂fourierBobylevμ := by
    rw [integral_prod _ hint1, fourierBobylev_collisionMeasure]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [fourierBobylevF1, gainTerm, κ, Kernel.constant]
  -- Step 6: the product integral
  have hSw : MeasurePreserving (fun p : 𝕊 × (Vel × Vel) => (p.2.1, (p.2.2, p.1)))
      (scattering.prod ((volume : Measure Vel).prod volume)) fourierBobylevμ :=
    (measurePreserving_prodAssoc (volume : Measure Vel) volume scattering).comp
      Measure.measurePreserving_swap
  have hHs : Measurable (fun p : 𝕊 × (Vel × Vel) => fourierBobylevH u η (p.2.1, (p.2.2, p.1))) :=
    hH.comp hSw.measurable
  have hint6 : Integrable (fun p : 𝕊 × (Vel × Vel) => fourierBobylevH u η (p.2.1, (p.2.2, p.1)))
      (scattering.prod ((volume : Measure Vel).prod volume)) := by
    refine fourierBobylev_integrable_prod hHs ?_
    simp only [fourierBobylevH, eNorm_mul, fourierBobylevE_enorm, one_mul, fourierBobylev_enorm_ofReal]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_prod_mul hu.eNorm.aemeasurable hu.eNorm.aemeasurable]
    exact ENNReal.mul_lt_top hfin hfin
  have step6 : ∫ q, fourierBobylevH u η q ∂fourierBobylevμ =
      ∫ σ, fourierBobylevV u (postV η 0 σ.val) * fourierBobylevV u (postW η 0 σ.val) ∂scattering := by
    have h := integral_map hSw.measurable.aemeasurable
      (hH.aestronglyMeasurable (μ := (scattering.prod ((volume : Measure Vel).prod volume)).map
        (fun p : 𝕊 × (Vel × Vel) => (p.2.1, (p.2.2, p.1)))))
    rw [hSw.map_eq] at h
    rw [h, integral_prod _ hint6]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [fourierBobylevH]
    exact integral_prod_mul (fun v => fourierBobylevE (postV η 0 σ.val) v * (u v : ℂ))
      (fun w => fourierBobylevE (postW η 0 σ.val) w * (u w : ℂ))
  -- pointwise identities
  have P1 : ∀ q, fourierBobylevF1 u η (fourierBobylevCn q) = fourierBobylevG1 u η (q.1, (q.2.1, ‖q.2.1‖ • q.2.2.val)) := by
    intro q
    obtain ⟨hv, hw⟩ := fourierBobylev_post_centre q.1 q.2.1 q.2.2.val
    simp only [fourierBobylevF1, fourierBobylevG1, fourierBobylevCn, hv, hw]
  have P2 : ∀ q : Vel × (Vel × 𝕊), fourierBobylevG1 u η (q.1, (‖q.2.1‖ • q.2.2.val, q.2.1)) =
      fourierBobylevG2 u η (q.1, (q.2.1, ⟪((1 / 2 : ℝ) * ‖q.2.1‖) • η, q.2.2.val⟫)) := by
    intro q
    have hr : ⟪η, q.1 + (1 / 2 : ℝ) • (‖q.2.1‖ • q.2.2.val)⟫ =
        ⟪η, q.1⟫ + ⟪((1 / 2 : ℝ) * ‖q.2.1‖) • η, q.2.2.val⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
      ring
    simp only [fourierBobylevG1, fourierBobylevG2, fourierBobylevE]
    rw [hr]
  have P3 : ∀ q : Vel × (Vel × 𝕊),
      fourierBobylevG2 u η (q.1, (q.2.1, ⟪((1 / 2 : ℝ) * ‖η‖) • q.2.1, q.2.2.val⟫)) =
        fourierBobylevH u η (fourierBobylevCn q) := by
    intro q
    have hcr : q.1 + (1 / 2 : ℝ) • q.2.1 - q.2.1 = q.1 - (1 / 2 : ℝ) • q.2.1 := by module
    have hr : ⟪postV η 0 q.2.2.val, q.1 + (1 / 2 : ℝ) • q.2.1⟫ +
        ⟪postW η 0 q.2.2.val, q.1 - (1 / 2 : ℝ) • q.2.1⟫ =
        ⟪η, q.1⟫ + ⟪((1 / 2 : ℝ) * ‖η‖) • q.2.1, q.2.2.val⟫ := by
      simp only [postV, postW, sub_zero, add_zero, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm q.2.1 q.2.2.val]
      ring
    have hE : fourierBobylevE (postV η 0 q.2.2.val) (q.1 + (1 / 2 : ℝ) • q.2.1) *
        fourierBobylevE (postW η 0 q.2.2.val) (q.1 - (1 / 2 : ℝ) • q.2.1) =
        Complex.exp (-((⟪η, q.1⟫ + ⟪((1 / 2 : ℝ) * ‖η‖) • q.2.1, q.2.2.val⟫ : ℝ) : ℂ) *
          Complex.I) := by
      unfold fourierBobylevE
      rw [← Complex.exp_add, ← hr]
      congr 1
      push_cast
      ring
    simp only [fourierBobylevG2, fourierBobylevH, fourierBobylevCn]
    rw [hcr, ← hE]
    ring
  have hab : ∀ p : Vel × Vel, ‖((1 / 2 : ℝ) * ‖p.2‖) • η‖ = ‖((1 / 2 : ℝ) * ‖η‖) • p.2‖ := by
    intro p
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    ring
  calc ∫ v, fourierBobylevE η v * ((∫ z, gainTerm κ u u v z ∂collisionMeasure : ℝ) : ℂ)
      = ∫ q, fourierBobylevF1 u η q ∂fourierBobylevμ := step1
    _ = ∫ q, fourierBobylevF1 u η (fourierBobylevCn q) ∂fourierBobylevμ := fourierBobylev_integral_Cn hF1
    _ = ∫ q, fourierBobylevG1 u η (q.1, (q.2.1, ‖q.2.1‖ • q.2.2.val)) ∂fourierBobylevμ :=
        integral_congr_ae (ae_of_all _ P1)
    _ = ∫ q, fourierBobylevG1 u η (q.1, (‖q.2.1‖ • q.2.2.val, q.2.1)) ∂fourierBobylevμ :=
        fourierBobylev_integral_map_congr (G := fourierBobylevG1 u η)
          (A := fun q : Vel × (Vel × 𝕊) => (q.1, (q.2.1, ‖q.2.1‖ • q.2.2.val)))
          (B := fun q : Vel × (Vel × 𝕊) => (q.1, (‖q.2.1‖ • q.2.2.val, q.2.1)))
          (by fun_prop) (by fun_prop) (fun F hF => fourierBobylev_radial_param hF) hG1
    _ = ∫ q, fourierBobylevG2 u η (q.1, (q.2.1, ⟪((1 / 2 : ℝ) * ‖q.2.1‖) • η, q.2.2.val⟫)) ∂fourierBobylevμ :=
        integral_congr_ae (ae_of_all _ P2)
    _ = ∫ q, fourierBobylevG2 u η (q.1, (q.2.1, ⟪((1 / 2 : ℝ) * ‖η‖) • q.2.1, q.2.2.val⟫)) ∂fourierBobylevμ :=
        fourierBobylev_integral_map_congr (G := fourierBobylevG2 u η)
          (A := fun q : Vel × (Vel × 𝕊) =>
            (q.1, (q.2.1, ⟪((1 / 2 : ℝ) * ‖q.2.1‖) • η, q.2.2.val⟫)))
          (B := fun q : Vel × (Vel × 𝕊) =>
            (q.1, (q.2.1, ⟪((1 / 2 : ℝ) * ‖η‖) • q.2.1, q.2.2.val⟫)))
          (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
          (fun F hF => fourierBobylev_sphere_param (a := fun p => ((1 / 2 : ℝ) * ‖p.2‖) • η)
            (b := fun p => ((1 / 2 : ℝ) * ‖η‖) • p.2) (by fun_prop) (by fun_prop) hab hF) hG2
    _ = ∫ q, fourierBobylevH u η (fourierBobylevCn q) ∂fourierBobylevμ := integral_congr_ae (ae_of_all _ P3)
    _ = ∫ q, fourierBobylevH u η q ∂fourierBobylevμ := (fourierBobylev_integral_Cn hH).symm
    _ = _ := step6

end BoltzmannBlowup.Torus
