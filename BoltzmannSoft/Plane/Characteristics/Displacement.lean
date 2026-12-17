module

public import BoltzmannSoft.Plane.Characteristics.Shift
public import BoltzmannSoft.Plane.Characteristics.Rays
public import BoltzmannSoft.Plane.Angular.Average

/-!
# Averaging planar outgoing velocities

For §2.1, `eq:shell` (2.2), `displacement_integral` combines the
simultaneous rotation of the incoming and outgoing directions with
the translated-profile bound. Both outgoing velocities are covered,
including displacements of arbitrarily small length. No bound on the
angular density is required.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft.Plane.LineEstimate

/-- Displacement v−v′ at a = −1 and v−w′ at a = 1, with u = v−w. -/
def displacement (a : ℝ) (u : Vel) (σ : Dir) : Vel :=
  (1 / 2 : ℝ) • (u + (a * ‖u‖) • σ.val)

/-- The displacement with negative sign gives the first outgoing velocity. -/
theorem displacement_v (v w : Vel) (σ : Dir) :
    v - displacement (-1) (v - w) σ = postV v w σ.val := by
  unfold displacement postV
  module

/-- The displacement with positive sign gives the second outgoing velocity. -/
theorem displacement_w (v w : Vel) (σ : Dir) :
    v - displacement 1 (v - w) σ = postW v w σ.val := by
  unfold displacement postW
  module

private theorem displacement_smul (a r : ℝ) (hr : 0 < r) (e σ : Dir) :
    displacement a (r • e.val) σ = r • displacement a e.val σ := by
  rw [displacement, displacement, norm_smul, Real.norm_of_nonneg hr.le]
  module

private theorem displacement_rotate (a : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (e σ : Dir) :
    displacement a (rotateDir R e).val (rotateDir R σ) = R (displacement a e.val σ) := by
  simp only [displacement, rotateDir, Isotropy.rotateDir, R.norm_map, map_smul, map_add]

private theorem displacement_norm {a : ℝ} (ha : |a| ≤ 1) (e σ : Dir) :
    ‖displacement a e.val σ‖ ≤ 1 := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have hs : ‖σ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  rw [displacement, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    he, mul_one]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1/2)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, he, hs]
  linarith only [ha]

/-- Pass from a radial shift to either outgoing velocity. This applies both to
the integrable radial majorant and to the shell indicator. -/
theorem weighted_displacement_integral (k : Kernel) (v : Vel) {a C : ℝ} (ha : |a| ≤ 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hfn : ∀ r, 0 ≤ r → 0 ≤ f r) (hC : 0 ≤ C)
    (hshift : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      Integrable (fun u : Vel => f ‖u‖ * profile k (v - c • u)) ∧
      (∫ u : Vel, f ‖u‖ * profile k (v - c • u)) ≤ C) :
    Integrable (fun z : CollisionSpace => angularWeight k (v - z.1) z.2 *
        (f ‖v - z.1‖ * profile k (v - displacement a (v - z.1) z.2))) collisionMeasure ∧
    (∫ z, angularWeight k (v - z.1) z.2 *
        (f ‖v - z.1‖ * profile k (v - displacement a (v - z.1) z.2)) ∂collisionMeasure) ≤ C := by
  let F := fun p : ℝ × Vel => ENNReal.ofReal (f p.1 * profile k (v - p.2))
  let G := fun z : CollisionSpace => angularWeight k (v - z.1) z.2 *
    (f ‖v - z.1‖ * profile k (v - displacement a (v - z.1) z.2))
  have hF : Measurable F := by unfold F profile bracket; fun_prop
  have hG : Measurable G := by
    have h := (measurable_angularWeight k).comp
      (show Measurable (fun z : CollisionSpace => (v - z.1, z.2)) by fun_prop)
    simp only [Function.comp_def] at h
    unfold G
    refine h.mul ?_
    unfold profile bracket displacement
    fun_prop
  have hm : Measurable (Function.uncurry (displacement a)) := by
    unfold Function.uncurry displacement
    fun_prop
  have hm' : Measurable (Function.uncurry (fun e σ : Dir => displacement a e.val σ)) := by
    unfold Function.uncurry displacement
    fun_prop
  have hc : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      (∫⁻ ω : Dir, radialAverage F (c • ω.val) ∂scattering) ≤ ENNReal.ofReal C := by
    intro c hc hc₁
    rw [radialAverage_integral hF c]
    obtain ⟨hi, h⟩ := hshift c hc hc₁
    refine Eq.trans_le (ofReal_integral_eq_lintegral_ofReal hi ?_).symm
      (ENNReal.ofReal_le_ofReal h)
    exact ae_of_all _ (fun u => mul_nonneg
      (hfn _ (norm_nonneg u)) (profile_pos k _).le)
  have hb : (∫⁻ z, ENNReal.ofReal (G z) ∂collisionMeasure) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) (lintegral_angular_average_le k
      (radialAverage_measurable hF) hc hm' (displacement_rotate a) (displacement_norm ha))
    rw [← collision_radialAverage k v hF hm (displacement_smul a)]
    refine lintegral_congr fun z => ?_
    exact ENNReal.ofReal_mul (angularWeight_nonneg k _ _)
  have hn : 0 ≤ᵐ[collisionMeasure] G := ae_of_all _ fun z =>
    mul_nonneg (angularWeight_nonneg k _ _) (mul_nonneg (hfn _ (norm_nonneg _))
      (profile_pos k _).le)
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    hG.aestronglyMeasurable hn).mp
      ((hb.trans_lt ENNReal.ofReal_lt_top).ne)
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp
    ((ofReal_integral_eq_lintegral_ofReal hi hn).trans_le hb)⟩

/-- Radial weight with the profile of one outgoing velocity and the full
angular density. -/
def shiftWeight (k : Kernel) (δ : ℝ) (v : Vel) (a : ℝ) (z : CollisionSpace) : ℝ :=
  angularWeight k (v - z.1) z.2 *
    (radial (degree k - δ) δ (bracket v) ‖v - z.1‖ *
      profile k (v - displacement a (v - z.1) z.2))

/-- Average in both directions before using the spatial shift estimate.
The resulting velocity decay is uniform in the angular cutoff. -/
theorem displacement_integral (k : Kernel) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel) {a : ℝ} (ha : |a| ≤ 1) :
    Integrable (shiftWeight k δ v a) collisionMeasure ∧
    (∫ z, shiftWeight k δ v a z ∂collisionMeasure) ≤ shiftCost (degree k) δ * bracket v ^ (-δ) := by
  refine weighted_displacement_integral k v ha
    (f := radial (degree k - δ) δ (bracket v)) ?_ (fun _ => radial_nonneg _ _ (bracket_pos v).le)
    ?_ (fun _ hc hc₁ => shift_integral k hd hd₁ hpd v hc hc₁)
  · unfold radial
    fun_prop
  · exact mul_nonneg (shiftCost_pos (by unfold degree; linarith only [k.neg]) hd hpd).le
      (Real.rpow_nonneg (bracket_pos v).le _)

end BoltzmannSoft.Plane.LineEstimate
