module

public import BoltzmannSoft.Plane.Angular.Majorant
public import BoltzmannSoft.Plane.Angular.Log

/-!
# The gain has smaller order than the frequency

Remark 4 on dimension two. Section 2.5, `eq:gain` (2.9). Theorem
`gain_small_uniform` gives the little-oh estimate with the square of the amplitude
explicit. The threshold is uniform in position, velocity in the unit ball and the
distribution under its envelope. It may depend on the fixed angular density. Use
local integrability inside a fixed ball and a small angular mean together with the
logarithmic radial bound outside. Theorem `gain_small` specialises this bound to
one distribution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Plane

open AngularGain AngularLog

/-- The divergent scale appearing in the singularity estimates. -/
theorem tendsto_log_scale :
    Tendsto (fun τ : ℝ => Real.log τ⁻¹ ^ (1 - 9 / 10 : ℝ)) (𝓝[>] (0 : ℝ)) atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 9 / 10)).comp
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

/-- The smallness threshold in (2.9) is independent of the envelope amplitude,
the particular distribution and position, for every fixed angular kernel. -/
theorem gain_small_uniform (k : Kernel) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ {f : Gas} {D : ℝ}, GasBall k D f →
      ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ x v : Vel, ‖v‖ ≤ 1 →
        |gain k f f t x v| ≤ D ^ 2 * (η * Real.log τ⁻¹ ^ (1 - 9 / 10 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := log_gaussian_bound k (c := 1 / 8) (by norm_num)
  have hk := factor_pos k
  let δ := η / (4 * factor k * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((mean_tendsto_zero k).eventually (gt_mem_nhds hδ))
  let N := ∫ u, innerMass k R u
  let L := fun τ : ℝ => Real.log τ⁻¹ ^ (1 - 9 / 10 : ℝ)
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) atTop := tendsto_log_scale
  have ht1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht1, hL.eventually (eventually_ge_atTop 1),
    (hL.const_mul_atTop (half_pos hη)).eventually (eventually_ge_atTop (factor k * N))]
    with τ ht h1 hL1 hN
  intro f D hf t ht' x v hv
  obtain ⟨hi, hb⟩ := hbound τ ht h1.le
  have hi' : Integrable (radial k τ) := hi
  have h0 := innerMass_integrable k R
  have hH : Integrable (fun u => innerMass k R u + δ * radial k τ u) :=
    h0.add (hi'.const_mul _)
  have hdom (u : Vel) : radial k τ u * mean k ‖u‖ ≤ innerMass k R u + δ * radial k τ u := by
    rcases lt_or_ge ‖u‖ R with h | h
    · rw [innerMass, indicator_of_mem (mem_ball_zero_iff.mpr h)]
      exact ((mul_le_of_le_one_right (radial_nonneg ..) (mean_le_one ..)).trans
        (radial_le_speed ..)).trans (le_add_of_nonneg_right (mul_nonneg hδ.le (radial_nonneg ..)))
    · rw [mul_comm (radial k τ u)]
      exact le_add_of_nonneg_of_le (innerMass_nonneg ..)
        (mul_le_mul_of_nonneg_right (hR _ h).le (radial_nonneg ..))
  refine (gain_bound hf (show 0 ≤ τ from le_of_lt ht) (by linarith [ht'.2]) x hv hH hdom).trans ?_
  rw [integral_add h0 (hi'.const_mul δ), integral_const_mul]
  have hb' : (∫ u, radial k τ u) ≤ C * (1 + L τ) := hb
  have hbδ : factor k * δ * C = η / 4 := by unfold δ; field_simp
  calc
    _ ≤ D ^ 2 * factor k * (N + δ * (C * (1 + L τ))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_refl N) (mul_le_mul_of_nonneg_left hb' hδ.le)) (by positivity)
    _ = D ^ 2 * (factor k * N + η / 4 * (1 + L τ)) := by rw [← hbδ]; ring
    _ ≤ D ^ 2 * (η * L τ) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
      linarith only [hN, mul_le_mul_of_nonneg_left hL1 hη.le]

/-- The gain term is little-oh of the singular scale on the slab in (2.9). -/
theorem gain_small {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ x v : Vel,
      ‖x‖ ≤ 1 → ‖v‖ ≤ 1 → |gain k f f t x v| ≤ η * Real.log τ⁻¹ ^ (1 - 9 / 10 : ℝ) := by
  filter_upwards [gain_small_uniform k (η := η / (D ^ 2 + 1)) (by positivity),
    tendsto_log_scale.eventually (eventually_ge_atTop 0)] with τ h hL
  intro t ht x v _ hv
  refine (h hf t ht x v hv).trans ?_
  rw [← mul_assoc, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith)) hL

end BoltzmannSoft.Plane
