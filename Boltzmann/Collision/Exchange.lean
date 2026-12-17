module

public import Boltzmann.Collision.Polar
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exchanging perpendicular integration variables

For `eq:large` (3.3) in §3, polar coordinates on both perpendicular planes
turn the measure identity into the exchange of the two columns of an
orthogonal frame. The statement `lintegral_exchange` starts with dρ
and normalised azimuth, as in the angular integrand. Consequently the
factor with dr on the right is r/|q|². Both sides can be infinite.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Metric Set
open scoped ENNReal Real

/-- Positive rescaling in a radial variable. -/
theorem lintegral_Ioi_dilate (F : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (∫⁻ s in Ioi (0 : ℝ), F s) = ENNReal.ofReal r * ∫⁻ ρ in Ioi (0 : ℝ), F (r * ρ) := by
  have hmap : (fun ρ => r * ρ) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact mul_pos hr hρ
    · intro hs
      exact ⟨s / r, div_pos hs hr, mul_div_cancel₀ s hr.ne'⟩
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x => r * x) r (Ioi 0) t :=
    fun t _ => by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt
  have hi : InjOn (fun x => r * x) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hr.ne' h
  conv_lhs => rw [← hmap]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi]
  simp only [abs_of_pos hr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Polar decomposition in the first variable retaining the azimuthal
average as part of the invariant law of frames. -/
theorem lintegral_polar_frame {F : Vel → Vel → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ h : Vel, ∫⁻ ω, F h ω ∂azimuth h) =
      ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ b, F (r • b.1) b.2 ∂frameLaw := by
  have hh : Measurable (fun h => ∫⁻ ω, F h ω ∂azimuth h) :=
    measurable_lintegral_azimuth measurable_id hF
  rw [lintegral_polar_vel hh]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hm : Measurable (fun p : Vel × Vel => F (r • p.1) p.2) :=
    hF.comp (show Measurable (fun p : Vel × Vel => (r • p.1, p.2)) by fun_prop)
  simp_rw [azimuth_smul (show r ≠ 0 from ne_of_gt hr), lintegral_frameLaw hm]

/-- A polar decomposition with an extra scalar variable. -/
theorem lintegral_polar_frame_aux {μ : Measure ℝ} [SFinite μ]
    {F : Vel → ℝ → Vel → ℝ≥0∞}
    (hF : Measurable (fun p : Vel × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    (∫⁻ h : Vel, ∫⁻ a, ∫⁻ ω, F h a ω ∂azimuth h ∂μ) =
      ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ a, ∫⁻ b, F (r • b.1) a b.2 ∂frameLaw ∂μ := by
  have hf (v : Vel) : Measurable (fun p : ℝ × Vel => F v p.1 p.2) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun p : Vel × Vel => ∫⁻ a, F p.1 a p.2 ∂μ) :=
    (hF.comp (show Measurable (fun p : (Vel × Vel) × ℝ => (p.1.1, p.2, p.1.2))
      by fun_prop)).lintegral_prod_right'
  have hs (v : Vel) : (∫⁻ a, ∫⁻ ω, F v a ω ∂azimuth v ∂μ) =
      ∫⁻ ω, ∫⁻ a, F v a ω ∂μ ∂azimuth v :=
    lintegral_lintegral_swap (hf v).aemeasurable
  simp_rw [hs]
  rw [lintegral_polar_frame (F := fun h ω => ∫⁻ a, F h a ω ∂μ) hg]
  congr 1
  refine lintegral_congr fun r => congrArg (ENNReal.ofReal (r ^ 2) * ·) ?_
  exact lintegral_lintegral_swap (hF.comp (show Measurable
    (fun p : (Vel × Vel) × ℝ => (r • p.1.1, p.2, p.1.2)) by fun_prop)).aemeasurable

private theorem radial_exchange_left {G : Vel → Vel → ℝ≥0∞} {r : ℝ}
    (hr : 0 < r) :
    (ENNReal.ofReal (r ^ 2) * ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ b,
      G (r • b.1) ((‖r • b.1‖ * ρ) • b.2) ∂frameLaw) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ b,
        G (r • b.1) (s • b.2) ∂frameLaw := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_dilate
    (fun s => ∫⁻ b, G (r • b.1) (s • b.2) ∂frameLaw) hr,
    ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← sq]
  congr 1
  refine lintegral_congr fun ρ => lintegral_congr_ae ?_
  filter_upwards [ae_frameLaw] with b hb
  rw [norm_smul, Real.norm_of_nonneg hr.le, hb.1, mul_one]

private theorem radial_exchange_right {G : Vel → Vel → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) {s : ℝ} (hs : 0 < s) :
    (ENNReal.ofReal (s ^ 2) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal (r / ‖s • b.1‖ ^ 2) * G (r • b.2) (s • b.1) ∂frameLaw) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ b,
        G (r • b.1) (s • b.2) ∂frameLaw := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have hm : Measurable (fun b : Vel × Vel => G (r • b.1) (s • b.2)) :=
    hG.comp (show Measurable (fun b : Vel × Vel => (r • b.1, s • b.2)) by fun_prop)
  rw [← preserve_frameLaw_swap.lintegral_comp hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_frameLaw] with b hb
  rw [norm_smul, Real.norm_of_nonneg hs.le, hb.1, mul_one, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
  rfl

/-- The exchange identity from the velocity-drop case of Lemma 2, expressed
in the normalised angular variables. Since s = |h| ρ, the three-dimensional
Jacobian and the two-dimensional polar Jacobian give r/|q|². -/
theorem lintegral_exchange {G : Vel → Vel → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ h : Vel, ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ω, G h ((‖h‖ * ρ) • ω) ∂azimuth h) =
      ∫⁻ q : Vel, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ e,
        ENNReal.ofReal (r / ‖q‖ ^ 2) * G (r • e) q ∂azimuth q := by
  have hm₁ : Measurable (fun p : Vel × ℝ × Vel => G p.1 ((‖p.1‖ * p.2.1) • p.2.2)) :=
    hG.comp (show Measurable (fun p : Vel × ℝ × Vel => (p.1, (‖p.1‖ * p.2.1) • p.2.2))
      by fun_prop)
  have hm₂ : Measurable (fun p : Vel × ℝ × Vel =>
      ENNReal.ofReal (p.2.1 / ‖p.1‖ ^ 2) * G (p.2.1 • p.2.2) p.1) :=
    Measurable.mul (by fun_prop) (hG.comp (show Measurable
      (fun p : Vel × ℝ × Vel => (p.2.1 • p.2.2, p.1)) by fun_prop))
  rw [lintegral_polar_frame_aux (F := fun h ρ ω => G h ((‖h‖ * ρ) • ω)) hm₁,
    lintegral_polar_frame_aux
      (F := fun q r e => ENNReal.ofReal (r / ‖q‖ ^ 2) * G (r • e) q) hm₂]
  congr 1
  have hswap : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      ∫⁻ b, G (p.1 • b.1) (p.2 • b.2) ∂frameLaw) :=
    Measurable.mul (by fun_prop) (hG.comp (show Measurable
      (fun p : (ℝ × ℝ) × (Vel × Vel) => (p.1.1 • p.2.1, p.1.2 • p.2.2))
      by fun_prop)).lintegral_prod_right'
  have hl := setLIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun r (hr : r ∈ Ioi (0 : ℝ)) => radial_exchange_left (G := G) hr)
  have hr := setLIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun s (hs : s ∈ Ioi (0 : ℝ)) => radial_exchange_right hG hs)
  exact hl.trans ((lintegral_lintegral_swap (f := fun r s => ENNReal.ofReal r *
    ∫⁻ b, G (r • b.1) (s • b.2) ∂frameLaw) hswap.aemeasurable).trans hr.symm)

end Boltzmann
