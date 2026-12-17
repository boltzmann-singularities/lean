module

public import Boltzmann.Uniqueness.Power
public import Boltzmann.Collision.Truncation

/-!
# The original scattering equation for competitors

For the §6 uniqueness class, the extra equalities used in `ClassicalAt`
follow from the angular equation of §1 itself. A local C² bound in (N)
gives a finite Hessian bound on each small-jump ball. No uniform control
of those bounds is needed. In (C) the full scattering integral converges
absolutely without a velocity differentiability hypothesis.

Section 6 (`sec:consequences`). See `ScatteringEquationAt.classical` and
`UniqueSolution.eq_of_scattering`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Set MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {p γ s t C : ℝ} {N : Bool} {L : AngularLaw s N}
    {g h : Vel → ℝ} {x v : Vel} {a : ℝ → ℝ} {μ : Measure ℝ}

/-- Finite compensated cost gives joint integrability in the angular and
partner variables after the azimuthal average. -/
theorem integrable_carlemanSlice_of_cost [SFinite μ] (ha : Measurable a)
    (hg : Measurable g) (hh : Continuous h)
    (hc : carlemanCost a μ (fun z => |g z|) h v < ∞) :
    Integrable (carlemanSlice a g h v) (volume.prod μ) := by
  have hm : StronglyMeasurable (carlemanSlice a g h v) :=
    (hg.comp measurable_fst).stronglyMeasurable.mul (measurable_angularDifference ha hh v)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  rw [lintegral_prod _ hm.measurable.norm.ennreal_ofReal.aemeasurable]
  simpa only [carlemanSlice, norm_mul, Real.norm_eq_abs, carlemanCost, angularDifference,
    velocityAverage, jump, smul_eq_mul, gainFactor, stretch] using hc

namespace Uniqueness

/-- Local C² regularity provides a finite constant on the small-jump ball
of each velocity. This constant may depend on the centre as well as time. -/
theorem Profile.regular_at (hg : Profile p t x C g) (h₂ : N = true → ContDiff ℝ 2 g)
    (v : Vel) : ∃ D : ℝ, RegularProfile N p t x v D g := by
  cases N with
  | false => exact ⟨C, hg, fun hn => False.elim (Bool.false_ne_true hn)⟩
  | true =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall v (L x v / 16)).exists_bound_of_continuousOn
      ((h₂ rfl).continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn
    have hl := L_pos x v
    have hw := W_pos p t x v
    let D := max C (B * L x v ^ 2 / W p t x v)
    refine ⟨D, hg.mono (le_max_left _ _), fun _ => ⟨h₂ rfl, fun w hw' => ?_⟩⟩
    have hmem : w ∈ closedBall v (L x v / 16) :=
      mem_closedBall.mpr (by rwa [dist_eq_norm])
    exact (hB w hmem).trans ((le_div_iff₀ (sq_pos_of_pos hl)).mpr
      ((div_le_iff₀ hw).mp (le_max_right _ _)))

/-- Absolute integrability for any profile in the uniqueness class at an
ordinary time and, for k ≥ 1, also at the focus, after averaging in azimuth. -/
theorem Profile.integrable_at (hg : Profile p t x C g) (hp : Parameters p γ s N)
    (A : AngularLaw s N) (ht : t ∈ Icc (0 : ℝ) 2) (ht' : k p γ s = 0 → t ≠ 1)
    (h₂ : N = true → ContDiff ℝ 2 g) (v : Vel) :
    Integrable (carlemanSlice (fun r => r ^ γ) g g v) (volume.prod A.μ) := by
  obtain ⟨D, hD⟩ := hg.regular_at h₂ v
  obtain ⟨K, _, ha⟩ := power_control hp.γ_gt hp.γ_le
  obtain ⟨R, _, h⟩ := carlemanCost_bound (B := ℝ) hp A
  have hc := h le_rfl ha ht ht' hg.velocityBound hD.toProfile.velocityNorm
    hg.continuous hD.velocityTaylor (Nat.zero_le (ell p γ s))
  have : SFinite A.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  exact integrable_carlemanSlice_of_cost ha.measurable hg.continuous.measurable hg.continuous
    (lt_of_le_of_lt hc ENNReal.ofReal_lt_top)

/-- Specialisation to an ordinary time, without a lower bound on k. -/
theorem Profile.integrable (hg : Profile p t x C g) (hp : Parameters p γ s N)
    (A : AngularLaw s N) (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1)
    (h₂ : N = true → ContDiff ℝ 2 g) (v : Vel) :
    Integrable (carlemanSlice (fun r => r ^ γ) g g v) (volume.prod A.μ) :=
  hg.integrable_at hp A ht (fun _ => ht') h₂ v

/-- Every continuous competitor with the stated velocity and envelope
bounds automatically satisfies the collision convergence condition. -/
theorem Profile.hasCollision (hg : Profile p t x C g) (hp : Parameters p γ s N)
    (A : AngularLaw s N) (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1)
    (h₂ : N = true → ContDiff ℝ 2 g) (v : Vel) :
    HasCollision γ A.μ g v (collision γ A.μ g g v) :=
  hasCollision_of_integrable hp A hg.continuous.measurable hg.nonneg
    (hg.tail (by linarith [hp.p_gt])) (hg.integrable hp A ht ht' h₂ v)

end Uniqueness

open scoped Real

/-- The original truncation θ ≥ b of the folded angular law in §1. -/
def AngularLaw.truncatedAngle (A : AngularLaw s N) (b : ℝ) : Measure ℝ :=
  (A.thetaMeasure.restrict (Ici b)).map rho

/-- The physical-angle truncation corresponds exactly to the lower
half-angle threshold tan(b/2). -/
theorem AngularLaw.truncatedAngle_eq (A : AngularLaw s N) {b : ℝ}
    (hb : b ∈ Ioc (0 : ℝ) (π / 2)) :
    A.truncatedAngle b = A.μ.restrict (Icc (rho b) 1) := by
  rw [truncatedAngle, μ, Measure.restrict_map measurable_rho measurableSet_Icc]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [A.ae_theta_mem] with θ hθ
  change b ≤ θ ↔ rho b ≤ rho θ ∧ rho θ ≤ 1
  rw [and_iff_left (rho_mem hθ).2]
  conv_rhs => rw [← angle_strictMono.le_iff_le, angle_rho hb, angle_rho hθ]

private theorem small_physical_angle :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioc (0 : ℝ) (π / 2) := by
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < π / 2 by positivity))] with b hb h
  exact ⟨hb, h.le⟩

/-- The half-angle chart tends to zero from the right at the pole. -/
theorem tendsto_rho_zero : Tendsto rho (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, small_physical_angle.mono fun _ h => (rho_mem h).1⟩
  have h : ContinuousAt rho 0 :=
    (Real.continuousAt_tan.mpr (show Real.cos ((0 : ℝ) / 2) ≠ 0 by simp)).comp
      (f := fun r : ℝ => r / 2)
      (show ContinuousAt (fun r : ℝ => r / 2) 0 by fun_prop)
  have h₀ : rho 0 = 0 := by simp [rho]
  have hlim := h.tendsto
  rw [h₀] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Collision convergence also holds with the original angular cutoff. -/
theorem HasCollision.tendsto_angle {A : AngularLaw s N} {q : ℝ}
    (hc : HasCollision γ A.μ g v q) :
    Tendsto (fun b => scatteringIntegral (fun r => r ^ γ) (A.truncatedAngle b) g g v)
      (𝓝[>] 0) (𝓝 q) := by
  refine (hc.2.comp tendsto_rho_zero).congr' ?_
  filter_upwards [small_physical_angle] with b hb
  rw [A.truncatedAngle_eq hb]
  rfl

/-- A pointwise equation using the scattering integral alone, with θ ≥ b
and b tending to zero for the singular law and no truncation for cutoff. -/
def ScatteringEquationAt (γ : ℝ) (A : AngularLaw s N) (f : Gas) (t : ℝ) (x v : Vel) : Prop :=
  ∃ q : ℝ, HasDerivAt (fun u => f u (x + (u - t) • v) v) q t ∧
    if N then Tendsto (fun b => scatteringIntegral (fun r => r ^ γ)
      (A.truncatedAngle b) (f t x) (f t x) v) (𝓝[>] 0) (𝓝 q)
    else scatteringIntegral (fun r => r ^ γ) A.μ (f t x) (f t x) v = q

/-- Conversion of the scattering equation into the form used in the
uniqueness proof. No derivative bound is part of the conversion. -/
theorem ScatteringEquationAt.classical {f : Gas} {T : ℝ} {A : AngularLaw s N}
    (h : ScatteringEquationAt γ A f t x v) (hp : Parameters p γ s N)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1)
    (hg : Uniqueness.Profile p t x C (f t x)) (h₂ : N = true → ContDiff ℝ 2 (f t x)) :
    ClassicalAt γ A.μ f T t x v := by
  have hc := hg.hasCollision hp A ht ht' h₂ v
  obtain ⟨q, hd, hq⟩ := h
  have he : q = collision γ A.μ (f t x) (f t x) v := by
    cases N with
    | true =>
      rw [ite_eq_left rfl] at hq
      exact tendsto_nhds_unique hq hc.tendsto_angle
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hq
      rw [← hq, scatteringIntegral_eq_carleman (by fun_prop) hg.continuous.measurable
        hg.continuous.measurable (hg.finite hg hp v), carleman_power]
  exact ⟨hc, he ▸ hd.hasDerivWithinAt⟩

/-- Uniqueness for a competitor satisfying the original equation of §1.
The coefficient in the decay bound is arbitrary. In particular no assumption
relates the competitor's angular limit to a transformed collision integral. -/
theorem UniqueSolution.eq_of_scattering {f h : Gas} {d : Vel → Vel → ℝ}
    {T : ℝ} {A : AngularLaw s N} (hu : UniqueSolution p γ A.μ N d f)
    (hp : Parameters p γ s N) (hT : T ∈ Icc (0 : ℝ) 2)
    (hi : ∀ x v, h 0 x v = d x v)
    (hn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ h t x v)
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => h z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ univ))
    (he : ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x v, ScatteringEquationAt γ A h t x v)
    (hv : N = true → ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x, ContDiff ℝ 2 (h t x))
    (hb : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v ≤ D * W p t x v) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v = f t x v := by
  refine hu T hT h ⟨hi, hn, hc, ?_, hv, hb⟩
  obtain ⟨D, hD, hd⟩ := hb
  intro t ht ht' x v
  have htc := Ioo_subset_Icc_self ht
  have hreg : Uniqueness.Profile p t x D (h t x) := by
    refine ⟨hD, Uniqueness.OnSlab.velocity hc htc x, fun w => ?_⟩
    rw [abs_of_nonneg (hn t htc x w)]
    exact hd t htc x w
  exact (he t ht ht' x v).classical hp (Icc_subset_Icc le_rfl hT.2 htc) ht' hreg
    (fun hN => hv hN t ht ht' x)

end Boltzmann
