module

public import BoltzmannSoft.Profile.Samples
public import BoltzmannSoft.Mild.Profiles
public import BoltzmannSoft.Angular.Polar

/-!
# Integrating the normalised profile

Section 2.5. `exterior_frequency_limit` proves the part of (2.10), `eq:profile`, on
‖w‖ > 2, with the exact relative speed. It applies dominated convergence
on the product of the sphere and the whole positive ray. The dominant
function retains a fixed Gaussian in z. This treats all z > 0 in
one integral, including the tail beyond the paper’s truncation at z = 2.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft

/-- Joint measurability in angle and the rescaled radius at a single
sample. The time and velocity have already been fixed at that sample. -/
theorem profile_ray_term_measurable {k : Kernel} {f : Gas} {d : ℝ}
    (hf : GasBall k (2 * d) f) (b : ℝ) (j : ℕ) (t : ℝ → ℝ) (v : ℝ → Vel) (τ : ℝ) :
    Measurable (fun p : Ray × ℝ => profileRayTerm k f d b j t v τ p.2 p.1) := by
  refine RadialScale.moving_ray_measurable (degree k) k.γ d
    (F := f (t τ) (parallelPoint b j τ (t τ) (v τ))) ?_ (v τ) τ
  exact hf.1.comp (show Measurable (fun w : Vel =>
    (t τ, parallelPoint b j τ (t τ) (v τ), w)) by fun_prop)

/-- Bound by a single function of z for every angle and all small τ. -/
theorem profile_ray_term_bound {k : Kernel} {f : Gas} {d b τ z : ℝ}
    (hf : GasBall k (2 * d) f) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1)
    (hL : 6 ≤ Real.log (τ⁻¹)) (hz : 0 < z) {j : ℕ} {t : ℝ → ℝ} {v : ℝ → Vel}
    (ht : t τ ≤ 1 - τ / 2) (hv : ‖v τ‖ ≤ 1) (hx : ‖parallelPoint b j τ (t τ) (v τ)‖ ≤ 1)
    (ω : Ray) :
    ‖profileRayTerm k f d b j t v τ z ω‖ ≤ RadialScale.majorant z :=
  RadialScale.moving_ray_bound (F := f (t τ) (parallelPoint b j τ (t τ) (v τ)))
    (degree_pos k).le k.gt_neg_three k.nonpos
    (hf.abs_le (t τ) (parallelPoint b j τ (t τ) (v τ))) hd hτ hτ' hL hz ht hv hx ω

/-- Arbitrary moving samples have the same limit for the normalised
exterior contribution, uniformly in the sense of the manuscript. -/
theorem exterior_frequency_limit {k : Kernel} {f : Gas} {d b : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => (∫ w in {w : Vel | 2 < ‖w‖}, ‖v τ - w‖ ^ k.γ *
      f (t τ) (parallelPoint b j τ (t τ) (v τ)) w) / profileScale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  have harea : (volume : Measure Vel).toSphere.real univ = 4 * Real.pi := by
    rw [Measure.real, sphere_area, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hc, hc'⟩ := radial_cut_bounds k hb hu j
  rw [← harea]
  let X := fun τ => parallelPoint b j τ (t τ) (v τ)
  refine RadialScale.exterior_frequency_limit (show Module.finrank ℝ Vel - 1 = 2 by simp [Vel])
    (u := 1 - b) (p := degree k) (γ := k.γ) (by norm_num [degree])
    (degree_pos k).le k.gt_neg_three k.nonpos hd hc hc' hs (hs.point hb j)
    (fun τ => f (t τ) (X τ)) ?_ (fun τ => hf.ball.abs_le (t τ) (X τ)) ?_ ?_
  · intro τ
    exact hf.ball.1.comp (show Measurable (fun w : Vel => (t τ, X τ, w)) by fun_prop)
  · filter_upwards [hs.time] with τ ht
    exact hf.ball.loss_integrable ht.2.ne (X τ) (v τ)
  · intro z hz hcross hcut ω
    exact normalised_ray_limit hf hd hb hu j hz hcross hcut hs ω

end BoltzmannSoft
