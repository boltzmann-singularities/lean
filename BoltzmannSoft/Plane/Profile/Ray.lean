module

public import BoltzmannSoft.Profile.MovingRay
public import BoltzmannSoft.Plane.Mild.Profiles

/-!
# The central radial profile in dimension two

In Remark 4 (Dimension two) following §2.6, the incoming exponent is
p = 2 + γ and β = 1/16. The common radial rescaling still gives the cutoff
z < 1/(1+a) on the characteristic x = v = 0. The power gain in
`eq:approx` (2.5) makes the correction to free transport vanish on
each fixed positive ray.

Main declarations `central_ray_limit` and `central_ray_bound`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.Plane

open RadialScale (velocity velocity_norm)

/-- The barrier and the power-improved approximation of §2.2 in the plane. -/
structure ProfileControl (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Pointwise domination by the transported Gaussian. -/
  ball : GasBall k (2 * d) f
  /-- High-speed convergence to the free solution. -/
  approx : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x w : Vel,
    |f t x w - free k d t x w| ≤ C * bracket w ^ (-kappa k) * envelope k t x w

/-- Central threshold in the Gaussian cutoff in (2.10). -/
def centralCut (k : Kernel) : ℝ := 1 / (1 + widthExponent k)

/-- The cutoff lies strictly inside the unit interval. -/
theorem centralCut_bounds (k : Kernel) : 0 < centralCut k ∧ centralCut k < 1 := by
  have h := widthExponent_pos k
  unfold centralCut
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ h)⟩

/-- Normalised contribution to the frequency from radius τ^(−z) and direction ω. -/
def centralRayTerm (k : Kernel) (f : Gas) (d τ z : ℝ) (ω : Dir) : ℝ :=
  f (1 - τ) 0 (velocity z ω.val τ) / (d * profile k (velocity z ω.val τ)) *
    RadialScale.weight (degree k) τ z

private theorem free_central_limit (k : Kernel) {d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (hne : z ≠ centralCut k) (ω : Dir) :
    Tendsto (fun τ => free k d (1 - τ) 0 (velocity z ω.val τ) /
        (d * profile k (velocity z ω.val τ))) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < centralCut k then 1 else 0)) := by
  refine (RadialScale.central_gaussian_limit (widthExponent_pos k)
    (by norm_num : (0 : ℝ) ≤ 1 / 16) hz hne).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  change 0 < τ at hτ
  have hV := velocity_norm z ω hτ
  let w := velocity z ω.val τ
  have hw : width k w = RadialScale.width (widthExponent k) (1 / 16) τ z := by
    rw [width, bracket, hV]
    rfl
  have hY : ‖(0 : Vel) - (1 - τ) • w + w‖ = τ ^ (1 - z) := by
    rw [show (0 : Vel) - (1 - τ) • w + w = τ • w by module,
      norm_smul, Real.norm_of_nonneg hτ.le, hV, sub_eq_add_neg,
      Real.rpow_add hτ, Real.rpow_one]
  rw [free, datum, mul_div_cancel_left₀ _ (mul_pos hd (profile_pos k w)).ne', hw, hY]

/-- Even on moving samples the normalised nonlinear correction vanishes
on every positive ray. -/
theorem ProfileControl.ray_limit {k : Kernel} {f : Gas} {d z : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d) (hz : 0 < z)
    {t : ℝ → ℝ} (ht : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Ioo (0 : ℝ) 1)
    (X : ℝ → Vel) (ω : Dir) :
    Tendsto (fun τ =>
      (f (t τ) (X τ) (velocity z ω.val τ) -
        free k d (t τ) (X τ) (velocity z ω.val τ)) /
      (d * profile k (velocity z ω.val τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hf.approx
  refine RadialScale.correction_limit (p := degree k) (C := C)
    (F := fun τ => f (t τ) (X τ)) (G := fun τ => free k d (t τ) (X τ))
    (kappa_pos k) hd hz ?_ ω
  filter_upwards [ht] with τ hτ
  intro w
  exact (h (t τ) ⟨hτ.1.le, hτ.2.le⟩ (X τ) w).trans
    (mul_le_mul_of_nonneg_left (envelope_le_profile k (t τ) (X τ) w)
      (mul_nonneg hC.le (Real.rpow_nonneg (bracket_pos _).le _)))

private theorem correction_central_limit {k : Kernel} {d z : ℝ} {f : Gas}
    (hf : ProfileControl k d f) (hd : 0 < d) (hz : 0 < z) (ω : Dir) :
    Tendsto (fun τ =>
      (f (1 - τ) 0 (velocity z ω.val τ) - free k d (1 - τ) 0 (velocity z ω.val τ)) /
        (d * profile k (velocity z ω.val τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  refine hf.ray_limit hd hz (t := fun τ => 1 - τ) ?_ (fun _ => 0) ω
  filter_upwards [hu, eventually_mem_nhdsWithin] with τ ht hτ
  change 0 < τ at hτ
  exact ⟨sub_pos.mpr ht, sub_lt_self _ hτ⟩

/-- The coefficient of the limiting logarithmic integral along every ray,
away from the unique radial threshold. -/
theorem central_ray_limit {k : Kernel} {d z : ℝ} {f : Gas}
    (hf : ProfileControl k d f) (hd : 0 < d) (hz : 0 < z)
    (hne : z ≠ centralCut k) (ω : Dir) :
    Tendsto (fun τ => centralRayTerm k f d τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 ((Ioo (0 : ℝ) (centralCut k)).indicator (fun y => y ^ (-9 / 10 : ℝ)) z)) := by
  have h := (correction_central_limit hf hd hz ω).add (free_central_limit k hd hz hne ω)
  rw [zero_add] at h
  have h' := h.mul (RadialScale.weight_limit (degree k) hz)
  have he : (if z < centralCut k then (1 : ℝ) else 0) * z ^ (-9 / 10 : ℝ) =
      (Ioo (0 : ℝ) (centralCut k)).indicator (fun y => y ^ (-9 / 10 : ℝ)) z := by
    by_cases hc : z < centralCut k <;> simp [hc, indicator, hz]
  rw [he] at h'
  refine h'.congr (fun τ => ?_)
  rw [← add_div, sub_add_cancel]
  rfl

/-- Measurability in the angular and radial variables at fixed τ. -/
theorem central_ray_measurable {k : Kernel} {d : ℝ} {f : Gas}
    (hf : ProfileControl k d f) (τ : ℝ) :
    Measurable (fun p : Dir × ℝ => centralRayTerm k f d τ p.2 p.1) := by
  let w := fun p : Dir × ℝ => velocity p.2 p.1.val τ
  have hw : Measurable w := by unfold w velocity; fun_prop
  have hm := hf.ball.1.comp (show Measurable (fun p : Dir × ℝ =>
    (1 - τ, (0 : Vel), w p)) by fun_prop)
  have hp := (profile_contDiff k).continuous.measurable
  have hW : Measurable (fun p : Dir × ℝ => RadialScale.weight (degree k) τ p.2) := by
    unfold RadialScale.weight RadialScale.radialBracket
    fun_prop
  exact (hm.div (measurable_const.mul (hp.comp hw))).mul hW

/-- An integrable bound valid simultaneously on all directions and radii. -/
theorem central_ray_bound {k : Kernel} {d τ z : ℝ} {f : Gas}
    (hf : ProfileControl k d f) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1)
    (hL : 6 ≤ Real.log (τ⁻¹)) (hz : 0 < z) (ω : Dir) :
    ‖centralRayTerm k f d τ z ω‖ ≤ RadialScale.majorant z := by
  let w := velocity z ω.val τ
  have hp := mul_pos hd (profile_pos k w)
  have hr : ‖f (1 - τ) 0 w / (d * profile k w)‖ ≤
      2 * (Real.exp 4 * Real.exp (-(z ^ 2))) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (hf.ball.abs_le (1 - τ) 0 w).trans ?_
    have h := RadialScale.gaussian_bound (x := (0 : Vel)) (t := 1 - τ) hτ hL
      (by linarith only [hτ]) (by simp) hz ω
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (profile_pos k w).le)
      (by positivity : 0 ≤ 2 * d)).trans_eq ?_
    ring
  simpa only [centralRayTerm, w, mul_one] using RadialScale.mul_weight_le_majorant
    (degree_pos k).le hτ hτ' hz hr (by norm_num : ‖(1 : ℝ)‖ ≤ 8)

end BoltzmannSoft.Plane
