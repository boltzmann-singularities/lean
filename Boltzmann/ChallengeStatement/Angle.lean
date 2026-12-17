module

public import Boltzmann.ChallengeStatement.Statement
public import Boltzmann.Uniqueness.Original

/-!
# Returning to the original polar angle

The challenge states (1.1) in the variables v, w, θ and azimuth, without
a change of variables in the partner velocity or the angle. We identify
both the absolute-convergence test and the scattering integral itself
with the half-angle version. This is used for both classes of kernels
and in both directions for the uniqueness statement in §6.

Equation (1.1) (`eq:boltz`). See `HasCollision.physical` and `scattering_of_physical`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology
open scoped Real ENNReal

/-- The half-angle formula for the outgoing direction at every ρ. -/
theorem direction_angle (z : Vel) (r : ℝ) (e : Vel) :
    BoltzmannChallenge.direction z (angle r) e = scatter (NormedSpace.normalize z) r e := by
  have h : 0 ≤ 1 + r ^ 2 := by positivity
  have hs : 2 * (r / √(1 + r ^ 2)) * (1 / √(1 + r ^ 2)) = 2 * r / (1 + r ^ 2) := by
    rw [← mul_div_assoc 2 r, div_mul_div_comm, Real.mul_self_sqrt h, mul_one]
  have hc : 2 * (1 / √(1 + r ^ 2)) ^ 2 - 1 = (1 - r ^ 2) / (1 + r ^ 2) := by
    rw [div_pow, Real.sq_sqrt h]
    field_simp
    ring
  rw [BoltzmannChallenge.direction, angle, Real.cos_two_mul, Real.sin_two_mul,
    Real.sin_arctan, Real.cos_arctan, hs, hc]
  rfl

/-- The direction used in the collision event is the one in the
original polar-angle description. -/
theorem direction_rho (z : Vel) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) (e : Vel) :
    BoltzmannChallenge.direction z θ e = scatter (NormedSpace.normalize z) (rho θ) e := by
  rw [← direction_angle, angle_rho hθ]

variable {γ : ℝ} {g : Vel → ℝ} {η : Measure ℝ}

private theorem continuous_gain (hg : Continuous g) (v w : Vel) :
    Continuous (fun p : ℝ × Vel =>
      let σ := scatter (NormedSpace.normalize (v - w)) p.1 p.2
      g (postW v w σ) * g (postV v w σ)) := by
  have hs : Continuous (fun p : ℝ × Vel =>
      scatter (NormedSpace.normalize (v - w)) p.1 p.2) := by
    unfold scatter
    fun_prop (disch := intros; positivity)
  exact (hg.comp (show Continuous (fun p : ℝ × Vel =>
    postW v w (scatter (NormedSpace.normalize (v - w)) p.1 p.2)) by
      unfold postW; fun_prop)).mul
    (hg.comp (show Continuous (fun p : ℝ × Vel =>
    postV v w (scatter (NormedSpace.normalize (v - w)) p.1 p.2)) by
      unfold postV; fun_prop))

/-- Integrating in the original polar angle gives exactly the same
scattering integral as using the measure pushed forward to the tangent
of the half-angle. -/
theorem scatteringIntegral_angle (γ : ℝ) (hg : Continuous g) (v : Vel)
    (hη : ∀ᵐ θ ∂η, θ ∈ Ioc (0 : ℝ) (π / 2)) :
    BoltzmannChallenge.Q γ η g v =
      scatteringIntegral (fun r => r ^ γ) (η.map rho) g g v := by
  unfold BoltzmannChallenge.Q scatteringIntegral
  apply integral_congr_ae
  filter_upwards with w
  congr 1
  have hm := ((continuous_gain hg v w).sub
    (continuous_const (y := g w * g v))).stronglyMeasurable
  erw [integral_map measurable_rho.aemeasurable
    (hm.integral_prod_right' (ν := azimuth (v - w))).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hη] with θ hθ
  apply integral_congr_ae
  filter_upwards with e
  rw [direction_rho (v - w) hθ]
  rfl

/-- The two absolute-convergence conditions agree, including for the
truncation of a noncutoff law. -/
theorem finiteScattering_angle (γ : ℝ) (hg : Continuous g) (v : Vel)
    (hη : ∀ᵐ θ ∂η, θ ∈ Ioc (0 : ℝ) (π / 2)) :
    BoltzmannChallenge.FiniteCollision γ η g v ↔
      FiniteScattering (fun r => r ^ γ) (η.map rho) g g v := by
  unfold BoltzmannChallenge.FiniteCollision FiniteScattering
  apply iff_of_eq
  congr 1
  apply lintegral_congr_ae
  filter_upwards with w
  have hm := (continuous_const (y := |‖v - w‖ ^ γ|)).mul
    ((continuous_gain hg v w).abs.add (continuous_const (y := |g w * g v|)))
  erw [lintegral_map (hm.measurable.ennreal_ofReal.lintegral_prod_right'
    (ν := azimuth (v - w))) measurable_rho]
  apply lintegral_congr_ae
  filter_upwards [hη] with θ hθ
  apply lintegral_congr_ae
  filter_upwards with e
  rw [direction_rho (v - w) hθ]
  rfl

variable {p s : ℝ} {N : Bool} {L : AngularLaw s N} {v : Vel}

/-- A finite truncation at a positive physical angle. -/
theorem HasCollision.finite_angle {q : ℝ} (hc : HasCollision γ L.μ g v q) (hg : Continuous g)
    {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) (π / 2)) :
    BoltzmannChallenge.FiniteCollision γ
      ((BoltzmannChallenge.angular L.β).restrict (Ici b)) g v := by
  apply (finiteScattering_angle γ hg v (ae_restrict_of_ae L.ae_theta_mem)).mpr
  change FiniteScattering _ (L.truncatedAngle b) _ _ _
  rw [L.truncatedAngle_eq hb]
  exact hc.1 _ (rho_mem hb).1

/-- The original collision law for a continuous decaying profile.
In (C) this identifies the full integral, and in (N) it identifies
the limit of angular truncations in θ. -/
theorem HasCollision.physical (hc : HasCollision γ L.μ g v (collision γ L.μ g g v))
    (hp : Parameters p γ s N) (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w, |g w| ≤ C * bracket w ^ (-p)) :
    BoltzmannChallenge.CollisionValue γ N L.β g v (collision γ L.μ g g v) := by
  unfold BoltzmannChallenge.CollisionValue
  cases N with
  | true =>
    rw [ite_eq_left rfl]
    refine ⟨fun _ hb => hc.finite_angle hg hb, hc.tendsto_angle.congr ?_⟩
    intro b
    exact (scatteringIntegral_angle γ hg v
      (ae_restrict_of_ae (s := Ici b) L.ae_theta_mem)).symm
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    have hf : FiniteScattering (fun r => r ^ γ) L.μ g g v :=
      finiteScattering_of_tail hp.p_gt hp.γ_gt hp.γ_le
        (fun _ hr => ⟨Real.rpow_nonneg hr _, le_rfl⟩) hC hC hb hb v
    refine ⟨(finiteScattering_angle γ hg v L.ae_theta_mem).mpr hf, ?_⟩
    exact (scatteringIntegral_angle γ hg v L.ae_theta_mem).trans
      ((scatteringIntegral_eq_carleman (by fun_prop) hg.measurable hg.measurable hf).trans
        (carleman_power γ L.μ g g v))

/-- Conversely a physical collision value is the scattering integral
used in the uniqueness proof. This direction uses only continuity. -/
theorem scattering_of_physical (hg : Continuous g) {q : ℝ}
    (h : BoltzmannChallenge.CollisionValue γ N L.β g v q) :
    if N then Tendsto (fun b => scatteringIntegral (fun r => r ^ γ)
      (L.truncatedAngle b) g g v) (𝓝[>] 0) (𝓝 q)
    else scatteringIntegral (fun r => r ^ γ) L.μ g g v = q := by
  unfold BoltzmannChallenge.CollisionValue at h
  by_cases hN : N = true
  · rw [ite_eq_left hN] at h ⊢
    exact h.2.congr fun b =>
      scatteringIntegral_angle γ hg v (ae_restrict_of_ae (s := Ici b) L.ae_theta_mem)
  · rw [ite_eq_right hN] at h ⊢
    exact (scatteringIntegral_angle γ hg v L.ae_theta_mem).symm.trans h.2

end Boltzmann
