module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Fourier.BobylevSphere
public import BoltzmannBlowup.Torus.Fourier.ProductCoeff
public import BoltzmannBlowup.Torus.Regularity.Signed

/-!
# Bobylev's formula for one time slice (§4.1, `eq:bob`)

For a phase function `h x v` on `𝕋³ × ℝ³` (represented on the unit cell)
whose velocity integral `ρ(x) = ∫ |h(x,v)| dv` is square integrable on the
cell, the collision operator `Q(h,h)` (constant kernel) is integrable on
`cell × ℝ³` and its phase coefficient is the right side of (4.1):

  `φ_k[Q(h,h)](η) = ∑_{p+j=k} (∫ φ_p(η⁺) φ_j(η⁻) dσ̄ - φ_p(η) φ_j(0))`.

Main declarations: `fourierBobylevQ` (the operator, definitionally `collisionRhs κ`
on a slice), `fourierBobylevQ_measurable`, `fourierBobylevQ_lintegral_le` (the `L¹` bound
`∬ |Q(h,h)| ≤ 2 ∫ ρ²`) and `fourierBobylev_core` (the identity). No periodicity of
`h` is needed: all integrals are over the cell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The collision operator `Q(h,h)(x,v)` with the constant kernel for a
phase function `h x v`; definitionally `collisionRhs κ` on the slice. -/
def fourierBobylevQ (h : Vel → Vel → ℝ) (x v : Vel) : ℝ := collisionRhs κ (fun _ => h) 0 x v

/-- The collision operator of a gas at time `s` is `fourierBobylevQ` of its slice. -/
private theorem collisionRhs_eq_fourierBobylevQ (g : Gas) (s : ℝ) (x v : Vel) :
    collisionRhs κ g s x v = fourierBobylevQ (g s) x v := rfl

/-- The velocity mass `ρ_h(x) = ∫ |h(x,v)| dv` of a phase function. -/
def fourierBobylevRho (h : Vel → Vel → ℝ) (x : Vel) : ℝ≥0∞ := ∫⁻ v, ‖h x v‖ₑ

/-- Joint measurability of `Q(h,h)`. -/
theorem fourierBobylevQ_measurable {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) :
    Measurable (fun p : Vel × Vel => fourierBobylevQ h p.1 p.2) := by
  have hb : BorelGas (fun _ : ℝ => h) := hm.comp (measurable_snd)
  exact Measurable.comp (g := fun z : ℝ × Vel × Vel => collisionRhs κ (fun _ => h) z.1 z.2.1 z.2.2)
    (f := fun p : Vel × Vel => ((0 : ℝ), p.1, p.2)) (collisionRhs_measurable hb) (by fun_prop)

/-- `|Q(u,u)(v)| ≤ ∫ |u(v')||u(w')| + |u(v)| ∫ |u|` for a velocity slice. -/
private theorem fourierBobylevQ_enorm_le (h : Vel → Vel → ℝ) (x v : Vel) :
    ‖fourierBobylevQ h x v‖ₑ ≤ (∫⁻ z, ‖h x (postV v z.1 z.2.val)‖ₑ * ‖h x (postW v z.1 z.2.val)‖ₑ
      ∂collisionMeasure) + ‖h x v‖ₑ * fourierBobylevRho h x := by
  unfold fourierBobylevQ collisionRhs gain loss gainTerm fourierBobylevRho
  refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
    simp [κ, Kernel.constant, eNorm_mul]
  · rw [eNorm_mul]
    refine mul_le_mul' le_rfl ((eNorm_integral_le_lintegral_eNorm _).trans
      (le_of_eq (lintegral_congr fun w => ?_)))
    simp [κ, Kernel.constant]

/-- The `L¹` bound `∫_cell ∫ |Q(h,h)| dv dx ≤ 2 ∫_cell ρ_h²`. -/
theorem fourierBobylevQ_lintegral_le {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) :
    ∫⁻ x in cell, ∫⁻ v, ‖fourierBobylevQ h x v‖ₑ ≤ 2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2 := by
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun x => ?_
  have hu : Measurable (h x) := hm.comp (measurable_const.prodMk measurable_id)
  calc ∫⁻ v, ‖fourierBobylevQ h x v‖ₑ
      ≤ ∫⁻ v, ((∫⁻ z, ‖h x (postV v z.1 z.2.val)‖ₑ * ‖h x (postW v z.1 z.2.val)‖ₑ
          ∂collisionMeasure) + ‖h x v‖ₑ * fourierBobylevRho h x) := lintegral_mono fun v => fourierBobylevQ_enorm_le h x v
    _ = (fourierBobylevRho h x) ^ 2 + fourierBobylevRho h x * fourierBobylevRho h x := by
        rw [lintegral_add_right _ (hu.eNorm.mul_const _), fourierBobylev_gain_lintegral hu,
          lintegral_mul_const _ hu.eNorm]
        rfl
    _ = 2 * fourierBobylevRho h x ^ 2 := by ring

/-! ### Velocity masses and slices -/

private theorem fourierBobylevRho_measurable {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) : Measurable (fourierBobylevRho h) :=
  hm.eNorm.lintegral_prod_right'

/-- The velocity mass is finite at almost every point of the cell. -/
theorem fourierBobylevRho_ae_lt_top {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) :
    ∀ᵐ x ∂(volume.restrict cell), fourierBobylevRho h x < ∞ := by
  filter_upwards [ae_lt_top ((fourierBobylevRho_measurable hm).pow_const 2) hρ.ne] with x hx
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h] at hx
  simp at hx

/-- The velocity mass is integrable on the cell. -/
private theorem fourierBobylevRho_lintegral_lt_top {h : Vel → Vel → ℝ}
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) : ∫⁻ x in cell, fourierBobylevRho h x < ∞ := by
  have hle : ∀ x, fourierBobylevRho h x ≤ 1 + fourierBobylevRho h x ^ 2 := by
    intro x
    rcases le_total (fourierBobylevRho h x) 1 with h1 | h1
    · exact h1.trans le_self_add
    · calc fourierBobylevRho h x = fourierBobylevRho h x * 1 := (mul_one _).symm
        _ ≤ fourierBobylevRho h x * fourierBobylevRho h x := mul_le_mul' le_rfl h1
        _ = fourierBobylevRho h x ^ 2 := (sq _).symm
        _ ≤ 1 + fourierBobylevRho h x ^ 2 := le_add_self
  calc ∫⁻ x in cell, fourierBobylevRho h x ≤ ∫⁻ x in cell, (1 + fourierBobylevRho h x ^ 2) := lintegral_mono hle
    _ = (∫⁻ x in cell, 1) + ∫⁻ x in cell, fourierBobylevRho h x ^ 2 :=
        lintegral_add_left measurable_const _
    _ < ∞ := by
        rw [setLIntegral_const, one_mul]
        exact ENNReal.add_lt_top.mpr ⟨fourierBobylev_volume_cell_lt_top, hρ⟩

/-- Measurability of a velocity slice. -/
theorem fourierBobylev_slice_measurable' {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) (x : Vel) : Measurable (h x) :=
  hm.comp (measurable_const.prodMk measurable_id)

/-- A velocity slice with finite mass is integrable. -/
theorem fourierBobylev_slice_integrable {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) {x : Vel} (hx : fourierBobylevRho h x < ∞) :
    Integrable (h x) :=
  ⟨(fourierBobylev_slice_measurable' hm x).aestronglyMeasurable, hx⟩

/-- The velocity transform is bounded by the velocity mass. -/
theorem fourierBobylevV_enorm_le (h : Vel → Vel → ℝ) (x ξ : Vel) : ‖fourierBobylevV (h x) ξ‖ₑ ≤ fourierBobylevRho h x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun v => ?_))
  rw [fourierBobylevE_mul_enorm, fourierBobylev_enorm_ofReal]

/-- Joint measurability of the velocity transform in position and frequency. -/
theorem fourierBobylevV_measurable {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) :
    Measurable (fun p : Vel × Vel => fourierBobylevV (h p.1) p.2) := by
  have h0 : Measurable (fun q : (Vel × Vel) × Vel => h q.1.1 q.2) :=
    Measurable.comp (g := fun p : Vel × Vel => h p.1 p.2)
        (f := fun q : (Vel × Vel) × Vel => (q.1.1, q.2)) hm (by fun_prop)
  have h1 : Measurable (fun q : (Vel × Vel) × Vel => fourierBobylevE q.1.2 q.2 * (h q.1.1 q.2 : ℂ)) :=
    (fourierBobylevE_measurable_comp (by fun_prop) (by fun_prop)).mul
      (Complex.measurable_ofReal.comp h0)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The squared velocity transform is bounded by the squared velocity mass. -/
theorem fourierBobylevV_sq_le (h : Vel → Vel → ℝ) (ξ : Vel) :
    ∫⁻ x in cell, ‖fourierBobylevV (h x) ξ‖ₑ ^ 2 ≤ ∫⁻ x in cell, fourierBobylevRho h x ^ 2 :=
  lintegral_mono fun x => pow_le_pow_left' (fourierBobylevV_enorm_le h x ξ) 2

/-- A measurable function with finite square integral is in `L²` of the cell. -/
private theorem fourierBobylev_memLp_two {a : Vel → ℂ} (ha : Measurable a)
    (hb : ∫⁻ x in cell, ‖a x‖ₑ ^ 2 < ∞) : MemLp a 2 (volume.restrict cell) := by
  rw [memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable]
  refine ⟨(ha.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hb
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

/-- Measurability of the velocity transform in position, at a fixed frequency. -/
theorem fourierBobylevV_measurable' {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (ξ : Vel) : Measurable (fun x => fourierBobylevV (h x) ξ) :=
  Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2) (f := fun x : Vel => (x, ξ))
    (fourierBobylevV_measurable hm) (by fun_prop)

/-- The velocity transform at a fixed frequency is in `L²` of the cell. -/
theorem fourierBobylevV_memLp {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) (ξ : Vel) :
    MemLp (fun x => fourierBobylevV (h x) ξ) 2 (volume.restrict cell) :=
  fourierBobylev_memLp_two ((fourierBobylevV_measurable hm).comp (f := fun x : Vel => (x, ξ)) (by fun_prop))
    (lt_of_le_of_lt (fourierBobylevV_sq_le h ξ) hρ)

/-- The phase coefficient of `h` is the cell coefficient of the velocity transforms. -/
theorem fourierBobylev_phi_eq_C {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) (p : Lattice) (ξ : Vel) :
    phi h p ξ = fourierBobylevC (fun x => fourierBobylevV (h x) ξ) p := by
  have h0 : Measurable (fun q : Vel × Vel => h q.2 q.1) :=
    Measurable.comp (g := fun p : Vel × Vel => h p.1 p.2)
      (f := fun q : Vel × Vel => (q.2, q.1)) hm (by fun_prop)
  have hmeas : Measurable (fun q : Vel × Vel => fourierBobylevE ξ q.1 * (fourierBobylevX p q.2 * (h q.2 q.1 : ℂ))) :=
    (fourierBobylevE_measurable_comp measurable_const measurable_fst).mul
      ((fourierBobylevX_measurable_comp p measurable_snd).mul (Complex.measurable_ofReal.comp h0))
  have hint : Integrable (fun q : Vel × Vel => fourierBobylevE ξ q.1 * (fourierBobylevX p q.2 * (h q.2 q.1 : ℂ)))
      (volume.prod (volume.restrict cell)) := by
    refine fourierBobylev_integrable_prod hmeas ?_
    simp only [fourierBobylevE_mul_enorm, fourierBobylevX_mul_enorm]
    rw [lintegral_lintegral_swap h0.eNorm.aemeasurable]
    exact fourierBobylevRho_lintegral_lt_top hρ
  rw [fourierBobylev_phi_eq, fourierBobylevC]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun v x => fourierBobylevE ξ v * (fourierBobylevX p x * (h x v : ℂ))) hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [fourierBobylevV]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  ring

/-- Measurability of the phase coefficient in the frequency. -/
theorem fourierBobylev_phi_measurable {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) (p : Lattice) : Measurable (fun ξ => phi h p ξ) := by
  have hVm := fourierBobylevV_measurable hm
  have h0 : Measurable (fun q : Vel × Vel => fourierBobylevV (h q.2) q.1) :=
    Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun q : Vel × Vel => (q.2, q.1)) hVm (by fun_prop)
  have h1 : Measurable (fun q : Vel × Vel => fourierBobylevX p q.2 * fourierBobylevV (h q.2) q.1) :=
    (fourierBobylevX_measurable_comp p measurable_snd).mul h0
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)).measurable
  have he : (fun ξ => phi h p ξ) = fun ξ => ∫ y in cell, fourierBobylevX p y * fourierBobylevV (h y) ξ :=
    funext fun ξ => fourierBobylev_phi_eq_C hm hρ p ξ
  rw [he]
  exact h2

/-- The velocity identity for the collision operator of one slice. -/
private theorem fourierBobylev_slice_velocity {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) {x : Vel} (hx : fourierBobylevRho h x < ∞)
    (η : Vel) :
    ∫ v, fourierBobylevE η v * (fourierBobylevQ h x v : ℂ) =
      (∫ σ, fourierBobylevV (h x) (postV η 0 σ.val) * fourierBobylevV (h x) (postW η 0 σ.val) ∂scattering) -
        fourierBobylevV (h x) η * fourierBobylevV (h x) 0 := by
  set u := h x
  have hu : Measurable u := fourierBobylev_slice_measurable' hm x
  have hi : Integrable u := fourierBobylev_slice_integrable hm hx
  set G : Vel → ℝ := fun v => ∫ z, gainTerm κ u u v z ∂collisionMeasure
  have hQeq : ∀ v, fourierBobylevQ h x v = G v - u v * ∫ w, u w := by
    intro v
    simp [fourierBobylevQ, collisionRhs, gain, loss, G, u, κ, Kernel.constant]
  have hb : BorelGas (fun _ : ℝ => h) := hm.comp (measurable_snd)
  have hGm : Measurable G :=
    Measurable.comp (g := fun z : ℝ × Vel × Vel => gain κ (fun _ => h) (fun _ => h) z.1 z.2.1 z.2.2)
      (f := fun v : Vel => ((0 : ℝ), x, v)) (gain_measurable κ hb hb) (by fun_prop)
  have hGint : Integrable (fun v => fourierBobylevE η v * (G v : ℂ)) := by
    refine ⟨((fourierBobylevE_measurable_comp measurable_const measurable_id).mul
      (Complex.measurable_ofReal.comp hGm)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [fourierBobylevE_mul_enorm, fourierBobylev_enorm_ofReal]
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_ : _ ≤ ∫⁻ v, ∫⁻ z,
      ‖u (postV v z.1 z.2.val)‖ₑ * ‖u (postW v z.1 z.2.val)‖ₑ ∂collisionMeasure) ?_
    · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
      simp [gainTerm, κ, Kernel.constant, eNorm_mul]
    · rw [fourierBobylev_gain_lintegral hu]
      exact ENNReal.pow_lt_top hx
  have hEu : Integrable (fun v => fourierBobylevE η v * (u v : ℂ)) := by
    refine ⟨((fourierBobylevE_measurable_comp measurable_const measurable_id).mul
      (Complex.measurable_ofReal.comp hu)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [fourierBobylevE_mul_enorm, fourierBobylev_enorm_ofReal]
    exact hx
  have hLint : Integrable (fun v => fourierBobylevE η v * ((u v * ∫ w, u w : ℝ) : ℂ)) := by
    refine (hEu.mul_const ((∫ w, u w : ℝ) : ℂ)).congr (ae_of_all _ fun v => ?_)
    simp only; push_cast; ring
  have h0 : fourierBobylevV u 0 = ((∫ w, u w : ℝ) : ℂ) := by
    simp only [fourierBobylevV, fourierBobylevE_zero, one_mul]
    exact integral_complex_ofReal
  calc ∫ v, fourierBobylevE η v * (fourierBobylevQ h x v : ℂ)
      = ∫ v, (fourierBobylevE η v * (G v : ℂ) - fourierBobylevE η v * ((u v * ∫ w, u w : ℝ) : ℂ)) := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [hQeq]; push_cast; ring
    _ = (∫ v, fourierBobylevE η v * (G v : ℂ)) - ∫ v, fourierBobylevE η v * ((u v * ∫ w, u w : ℝ) : ℂ) :=
        integral_sub hGint hLint
    _ = _ := by
        rw [fourierBobylev_velocity hu hi η, h0, fourierBobylevV, ← integral_mul_const]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only; push_cast; ring

/-- **Bobylev's formula** (4.1) on `𝕋³ × ℝ³` for one slice: if `h` is
measurable and `ρ_h ∈ L²(cell)`, the phase coefficient of `Q(h,h)` at mode
`k` and velocity frequency `η` is the right side of (4.1) for the
coefficients of `h` (`bobylevRhs` only uses the family at the given time). -/
theorem fourierBobylev_core {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) (k : Lattice) (η : Vel) (s : ℝ) :
    phi (fourierBobylevQ h) k η = bobylevRhs (fun _ => phi h) k s η := by
  have hQm := fourierBobylevQ_measurable hm
  have hVm := fourierBobylevV_measurable hm
  have hae := fourierBobylevRho_ae_lt_top hm hρ
  have hρm := fourierBobylevRho_measurable hm
  -- Step 1: exchange the velocity and position integrals
  have hQ0 : Measurable (fun q : Vel × Vel => fourierBobylevQ h q.2 q.1) :=
    Measurable.comp (g := fun p : Vel × Vel => fourierBobylevQ h p.1 p.2)
      (f := fun q : Vel × Vel => (q.2, q.1)) hQm (by fun_prop)
  have hint1 : Integrable (fun q : Vel × Vel => fourierBobylevE η q.1 * (fourierBobylevX k q.2 * (fourierBobylevQ h q.2 q.1 : ℂ)))
      (volume.prod (volume.restrict cell)) := by
    refine fourierBobylev_integrable_prod ((fourierBobylevE_measurable_comp measurable_const measurable_fst).mul
      ((fourierBobylevX_measurable_comp k measurable_snd).mul (Complex.measurable_ofReal.comp hQ0))) ?_
    simp only [fourierBobylevE_mul_enorm, fourierBobylevX_mul_enorm]
    rw [lintegral_lintegral_swap hQ0.eNorm.aemeasurable]
    exact lt_of_le_of_lt (fourierBobylevQ_lintegral_le hm) (ENNReal.mul_lt_top (by norm_num) hρ)
  have step1 : phi (fourierBobylevQ h) k η =
      ∫ x in cell, fourierBobylevX k x * ∫ v, fourierBobylevE η v * (fourierBobylevQ h x v : ℂ) := by
    rw [fourierBobylev_phi_eq]
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap (f := fun v x => fourierBobylevE η v * (fourierBobylevX k x * (fourierBobylevQ h x v : ℂ))) hint1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    ring
  -- the two factors of the gain as functions of `(x, σ)`
  set A : Vel → Metric.sphere (0 : Vel) 1 → ℂ := fun x σ => fourierBobylevV (h x) (postV η 0 σ.val)
  set B : Vel → Metric.sphere (0 : Vel) 1 → ℂ := fun x σ => fourierBobylevV (h x) (postW η 0 σ.val)
  have hAm : Measurable (fun q : Vel × Metric.sphere (0 : Vel) 1 => A q.1 q.2) :=
    Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun q : Vel × Metric.sphere (0 : Vel) 1 => (q.1, postV η 0 q.2.val)) hVm
      (by unfold postV; fun_prop)
  have hBm : Measurable (fun q : Vel × Metric.sphere (0 : Vel) 1 => B q.1 q.2) :=
    Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun q : Vel × Metric.sphere (0 : Vel) 1 => (q.1, postW η 0 q.2.val)) hVm
      (by unfold postW; fun_prop)
  have hABle : ∀ x σ, ‖A x σ * B x σ‖ₑ ≤ fourierBobylevRho h x ^ 2 := fun x σ => by
    rw [eNorm_mul, sq]
    exact mul_le_mul' (fourierBobylevV_enorm_le h x _) (fourierBobylevV_enorm_le h x _)
  have hGm : Measurable (fun x => ∫ σ, A x σ * B x σ ∂scattering) :=
    ((hAm.mul hBm).stronglyMeasurable.integral_prod_right' (ν := scattering)).measurable
  have hGle : ∀ x, ‖∫ σ, A x σ * B x σ ∂scattering‖ₑ ≤ fourierBobylevRho h x ^ 2 := fun x => by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (lintegral_mono fun σ => hABle x σ).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have hLm : Measurable (fun x => fourierBobylevV (h x) η * fourierBobylevV (h x) 0) :=
    (Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun x : Vel => (x, η)) hVm (by fun_prop)).mul
    (Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun x : Vel => (x, (0 : Vel))) hVm (by fun_prop))
  have hLle : ∀ x, ‖fourierBobylevV (h x) η * fourierBobylevV (h x) 0‖ₑ ≤ fourierBobylevRho h x ^ 2 := fun x => by
    rw [eNorm_mul, sq]
    exact mul_le_mul' (fourierBobylevV_enorm_le h x _) (fourierBobylevV_enorm_le h x _)
  have hI1 : Integrable (fun x => fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering)
      (volume.restrict cell) := by
    refine ⟨((fourierBobylevX_measurable_comp k measurable_id).mul hGm).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [fourierBobylevX_mul_enorm']
    exact lt_of_le_of_lt (lintegral_mono hGle) hρ
  have hI2 : Integrable (fun x => fourierBobylevX k x * (fourierBobylevV (h x) η * fourierBobylevV (h x) 0))
      (volume.restrict cell) := by
    refine ⟨((fourierBobylevX_measurable_comp k measurable_id).mul hLm).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [fourierBobylevX_mul_enorm']
    exact lt_of_le_of_lt (lintegral_mono hLle) hρ
  -- Step 2: the velocity identity at almost every position
  have step2 : ∫ x in cell, fourierBobylevX k x * ∫ v, fourierBobylevE η v * (fourierBobylevQ h x v : ℂ) =
      (∫ x in cell, fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering) -
        ∫ x in cell, fourierBobylevX k x * (fourierBobylevV (h x) η * fourierBobylevV (h x) 0) := by
    rw [← integral_sub hI1 hI2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [fourierBobylev_slice_velocity hm hx η, mul_sub]
  -- Step 3: the gain, by the product formula on the torus
  have step3 : ∫ x in cell, fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering =
      ∑' p, ∫ σ, phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val) ∂scattering := by
    have hint : Integrable (fun q : Vel × Metric.sphere (0 : Vel) 1 =>
        fourierBobylevX k q.1 * (A q.1 q.2 * B q.1 q.2)) ((volume.restrict cell).prod scattering) := by
      refine fourierBobylev_integrable_prod ((fourierBobylevX_measurable_comp k measurable_fst).mul (hAm.mul hBm)) ?_
      simp only [fourierBobylevX_mul_enorm']
      refine lt_of_le_of_lt (lintegral_mono fun x => (lintegral_mono fun σ => hABle x σ).trans
        (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))) hρ
    have hphi : ∀ p : Lattice, Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
        phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val)) := fun p =>
      ((fourierBobylev_phi_measurable hm hρ p).comp (by unfold postV; fun_prop)).mul
        ((fourierBobylev_phi_measurable hm hρ (k - p)).comp (by unfold postW; fun_prop))
    have hsum : ∀ σ : Metric.sphere (0 : Vel) 1,
        ∑' p : Lattice, ‖phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val)‖ₑ ≤
          2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2 := by
      intro σ
      simp_rw [fourierBobylev_phi_eq_C hm hρ, eNorm_mul]
      refine (fourierBobylev_torus_bound (fourierBobylevV_measurable' hm _) (fourierBobylevV_measurable' hm _) (fourierBobylevV_memLp hm hρ _) (fourierBobylevV_memLp hm hρ _) k).trans ?_
      rw [two_mul]
      exact add_le_add (fourierBobylevV_sq_le h _) (fourierBobylevV_sq_le h _)
    calc ∫ x in cell, fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering
        = ∫ x in cell, ∫ σ, fourierBobylevX k x * (A x σ * B x σ) ∂scattering := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          exact (integral_const_mul (μ := scattering) _ _).symm
      _ = ∫ σ, (∫ x in cell, fourierBobylevX k x * (A x σ * B x σ)) ∂scattering :=
          integral_integral_swap (f := fun x σ => fourierBobylevX k x * (A x σ * B x σ)) hint
      _ = ∫ σ, ∑' p, phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val) ∂scattering := by
          refine integral_congr_ae (ae_of_all _ fun σ => ?_)
          simp_rw [fourierBobylev_phi_eq_C hm hρ]
          exact ((fourierBobylev_torus_hasSum (fourierBobylevV_measurable' hm _) (fourierBobylevV_measurable' hm _) (fourierBobylevV_memLp hm hρ _) (fourierBobylevV_memLp hm hρ _) k).tsum_eq).symm
      _ = ∑' p, ∫ σ, phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val) ∂scattering := by
          refine integral_tsum (fun p => (hphi p).aestronglyMeasurable) ?_
          rw [← lintegral_tsum (fun p => (hphi p).eNorm.aemeasurable)]
          have hc : ∫⁻ _ : Metric.sphere (0 : Vel) 1, (2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2)
              ∂scattering = 2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2 := by
            rw [lintegral_const, measure_univ, mul_one]
          refine ne_top_of_le_ne_top ?_ ((lintegral_mono hsum).trans hc.le)
          exact ENNReal.mul_ne_top (by norm_num) hρ.ne
  -- Step 4: the loss, by the product formula on the torus
  have step4 : ∫ x in cell, fourierBobylevX k x * (fourierBobylevV (h x) η * fourierBobylevV (h x) 0) =
      ∑' p, phi h p η * phi h (k - p) 0 := by
    simp_rw [fourierBobylev_phi_eq_C hm hρ]
    exact ((fourierBobylev_torus_hasSum (fourierBobylevV_measurable' hm _) (fourierBobylevV_measurable' hm _) (fourierBobylevV_memLp hm hρ _) (fourierBobylevV_memLp hm hρ _) k).tsum_eq).symm
  rw [step1, step2, step3, step4]
  rfl

/-- `bobylevRhs F k s η` depends on the family `F` only through its slice at time `s`. -/
private theorem bobylevRhs_congr_slice {F G : ℝ → Lattice → Vel → ℂ} {s : ℝ}
    (h : F s = G s) (k : Lattice) (η : Vel) : bobylevRhs F k s η = bobylevRhs G k s η := by
  simp only [bobylevRhs, bobylevGain, bobylevLoss, h]

/-- Bobylev's formula (4.1) at time `s` for a gas, in terms of `coef`. -/
theorem fourierBobylev_core_coef {g : Gas} {s : ℝ}
    (hm : Measurable (fun p : Vel × Vel => g s p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho (g s) x ^ 2 < ∞) (k : Lattice) (η : Vel) :
    phi (fun x v => collisionRhs κ g s x v) k η = bobylevRhs (coef g) k s η :=
  -- Name both families: left to unification, the kernel has to identify
  -- `fun _ => phi (g s)` with `coef g` and first tries `phi (g s) = phi (g t)`,
  -- which unfolds the Bochner integral and does not finish in a full replay.
  (fourierBobylev_core hm hρ k η s).trans
    (bobylevRhs_congr_slice (F := fun _ => phi (g s)) (G := coef g) rfl k η)

end BoltzmannBlowup.Torus
