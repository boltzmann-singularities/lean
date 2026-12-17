module

public import Boltzmann.Equation
public import Boltzmann.Geometry.OrdinaryPointwise

/-!
# Finiteness for truncated angular kernels

For `eq:boltz` and the limits in §§4–5, conservation of energy makes the
product of the two outgoing velocity brackets at least the bracket of
the incoming partner. This yields a single integrable majorant for gain
and loss at every fixed incoming velocity.

Equation (1.1) (`eq:boltz`). See `product_tail_le` and `finiteScattering_of_tail`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Metric
open scoped ENNReal RealInnerProductSpace

/-- The convolution with a polynomial tail is finite in the full range
of kinetic exponents, including the singularity at zero relative speed. -/
theorem integrable_radial_tail {p γ : ℝ} (hp : 4 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (v : Vel) : Integrable (fun w : Vel => ‖v - w‖ ^ γ * bracket w ^ (-p)) := by
  have hm : Integrable (fun w : Vel => ‖w‖ * bracket w ^ (-p)) := by
    simpa only [pow_one] using (integrable_moment_bracket_rpow_neg_iff 1 p).mpr
      (by norm_num; linarith)
  have hi := ((Geometry.integrable_localKernel hγ).comp_sub_right v).add
    (((integrable_bracket_rpow_neg (show 3 < p by linarith)).const_mul ‖v‖).add hm)
  apply hi.mono' (by unfold bracket; fun_prop)
  refine Eventually.of_forall fun w => ?_
  have hw := bracket_pos w
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Pi.add_apply]
  by_cases h : ‖w - v‖ < 1
  · rw [Geometry.localKernel, indicator_of_mem (mem_ball_zero_iff.mpr h), norm_sub_rev w]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))).trans
        (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (Geometry.localKernel_nonneg _ _)
    rw [← add_mul]
    have hr : 1 ≤ ‖v - w‖ := by rw [norm_sub_rev]; exact le_of_not_gt h
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le hr hγ').trans
      (by rw [Real.rpow_one]; exact norm_sub_le _ _)

/-- The energy identity also holds at coincident velocities, where
the normalised incoming direction is zero. -/
theorem scatter_energy (v w ω : Vel) (hω : ‖ω‖ = 1 ∧ ⟪v - w, ω⟫ = 0) (ρ : ℝ) :
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    ‖postV v w σ‖ ^ 2 + ‖postW v w σ‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  by_cases hvw : v = w
  · subst w
    have h : ∀ σ : Vel, postV v v σ = v ∧ postW v v σ = v := by
      intro σ
      simp only [postV, postW, sub_self, norm_zero, zero_smul]
      constructor <;> module
    exact congrArg₂ (· + ·) (congrArg (fun u : Vel => ‖u‖ ^ 2) (h _).1)
      (congrArg (fun u : Vel => ‖u‖ ^ 2) (h _).2)
  · exact collision_energy _ _ _ (norm_scatter
      (NormedSpace.norm_normalize (sub_ne_zero.mpr hvw)) hω.1
      (by rw [NormedSpace.normalize, real_inner_smul_left, hω.2, mul_zero]) ρ)

/-- Product tail estimate for two outgoing velocities. -/
theorem product_tail_le {p Cg Ch : ℝ} {g h : Vel → ℝ} (hp : 0 ≤ p)
    (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch) (hg : ∀ w, |g w| ≤ Cg * bracket w ^ (-p))
    (hh : ∀ w, |h w| ≤ Ch * bracket w ^ (-p)) (u z w : Vel)
    (he : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖z‖ ^ 2) :
    |g u * h z| ≤ Cg * Ch * bracket w ^ (-p) := by
  have hu := bracket_pos u
  have hz := bracket_pos z
  have hb : bracket w ≤ bracket u * bracket z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, bracket_sq, bracket_sq, bracket_sq]
    nlinarith only [he, mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖z‖)]
  rw [abs_mul]
  calc
    _ ≤ (Cg * bracket u ^ (-p)) * (Ch * bracket z ^ (-p)) :=
      mul_le_mul (hg u) (hh z) (abs_nonneg _) (by positivity)
    _ = Cg * Ch * (bracket u * bracket z) ^ (-p) := by
      rw [Real.mul_rpow hu.le hz.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (bracket_pos w) hb (by linarith)) (by positivity)

/-- Every finite angular truncation has finite gain and loss, uniformly
in the azimuth. The velocity profiles need only a pointwise tail bound. -/
theorem finiteScattering_of_tail {a : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p γ Cg Ch : ℝ} {g h : Vel → ℝ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (ha : ∀ r : ℝ, 0 ≤ r → 0 ≤ a r ∧ a r ≤ r ^ γ) (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch)
    (hg : ∀ w, |g w| ≤ Cg * bracket w ^ (-p))
    (hh : ∀ w, |h w| ≤ Ch * bracket w ^ (-p)) (v : Vel) :
    FiniteScattering a μ g h v := by
  let G := fun w : Vel => (2 * Cg * Ch) * (‖v - w‖ ^ γ * bracket w ^ (-p))
  have hi : Integrable G := (integrable_radial_tail (by linarith : 4 < p) hγ hγ' v).const_mul _
  have hG : 0 ≤ᵐ[volume] G := Eventually.of_forall fun w => by
    have := bracket_pos w
    change 0 ≤ G w
    unfold G
    positivity
  apply lt_of_le_of_lt (b := ∫⁻ w : Vel, ENNReal.ofReal (G w) * μ univ)
  · apply lintegral_mono
    intro w
    dsimp only
    rw [← lintegral_const]
    apply lintegral_mono
    intro ρ
    have hh' : ENNReal.ofReal (G w) =
        ∫⁻ _ : Vel, ENNReal.ofReal (G w) ∂azimuth (v - w) := by
      rw [lintegral_const, measure_univ, mul_one]
    dsimp only
    rw [hh']
    apply lintegral_mono_ae
    filter_upwards [ae_azimuth (v - w)] with ω hω
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    have hprod := product_tail_le (by linarith : 0 ≤ p) hCg hCh hg hh
    have hg' := hprod (postW v w σ) (postV v w σ) w
      (by linarith only [show ‖postV v w σ‖ ^ 2 + ‖postW v w σ‖ ^ 2 =
        ‖v‖ ^ 2 + ‖w‖ ^ 2 from scatter_energy v w ω hω ρ, sq_nonneg ‖v‖])
    have hl' := hprod w v w (le_add_of_nonneg_right (sq_nonneg _))
    apply ENNReal.ofReal_le_ofReal
    have hrad := ha ‖v - w‖ (norm_nonneg _)
    exact (mul_le_mul ((abs_of_nonneg hrad.1).le.trans hrad.2)
      (add_le_add hg' hl') (by positivity) (by positivity)).trans_eq (by unfold G; ring)
  · rw [lintegral_mul_const' _ _ (measure_ne_top _ _),
      ← ofReal_integral_eq_lintegral_ofReal hi hG]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end Boltzmann
