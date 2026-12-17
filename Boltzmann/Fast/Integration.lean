module

public import Boltzmann.Fast.Majorant
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrable majorants in velocity space

In §2, between `eq:slow` (2.2) and `eq:radial` (2.4), there are three estimates to
integrate. The local singularity in `localPower` is translated with v,
so its integral is independent of v. `damped` gives a bound integrable
locally in time before one, even when all derivatives hit the fast factor.
`remainder` is independent of time and integrable when at least one
derivative hits the slow factor.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set Filter Metric

/-- Speeds above the threshold R. -/
def exterior (R : ℝ) : Set Vel := (fun z : Vel => ‖z‖) ⁻¹' Ioi R

/-- The annulus on which the full lower power estimate holds. -/
def annulus (R u : ℝ) : Set Vel := (fun z : Vel => ‖z‖) ⁻¹' Ioc R (1 / u)

/-- The exterior region is measurable. -/
theorem measurableSet_exterior (R : ℝ) : MeasurableSet (exterior R) :=
  measurableSet_Ioi.preimage measurable_norm

/-- The annulus is measurable. -/
theorem measurableSet_annulus (R u : ℝ) : MeasurableSet (annulus R u) :=
  measurableSet_Ioc.preimage measurable_norm

/-- A localised velocity kernel, with two units of room for translation. -/
def localPower (γ R : ℝ) : Vel → ℝ :=
  (ball 0 (R + 2)).indicator (fun z : Vel => ‖z‖ ^ γ)

/-- The localised power is nonnegative. -/
theorem localPower_nonneg (γ R : ℝ) (z : Vel) : 0 ≤ localPower γ R z :=
  indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg w) _) _

/-- Local integrability follows precisely from the lower bound on γ. -/
theorem integrable_localPower {γ : ℝ} (hγ : -3 < γ) (R : ℝ) :
    Integrable (localPower γ R) := by
  rw [localPower, integrable_indicator_iff measurableSet_ball]
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  apply integrableOn_ball_of_norm_le_rpow (α := -γ) (C := 1)
    (by rw [hd]; norm_num) (by rw [hd]; push_cast; linarith) _
    ((measurable_norm.pow_const γ).aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity), neg_neg, one_mul]

/-- The local part of the bound on the joint majorant. -/
def localPart (p γ s : ℝ) (N : Bool) (R : ℝ) (v z : Vel) : ℝ :=
  nearCoeff p γ s N R * localPower γ R (z - v)

/-- The integrated local contribution has no velocity dependence. -/
def localCost (p γ s : ℝ) (N : Bool) (R : ℝ) : ℝ :=
  nearCoeff p γ s N R * (∫ z, localPower γ R z)

/-- Uniform upper majorant built out of the local kernel and a radial profile. -/
def combine (p γ s : ℝ) (N : Bool) (R : ℝ) (v : Vel) (g : ℝ → ℝ) (z : Vel) : ℝ :=
  localPart p γ s N R v z + tailCoeff p γ s N * (exterior R).indicator (fun w => g ‖w‖) z

/-- The corresponding integrated estimate. -/
def cost (p γ s : ℝ) (N : Bool) (R : ℝ) (g : ℝ → ℝ) : ℝ :=
  localCost p γ s N R + tailCoeff p γ s N * (∫ z in exterior R, g ‖z‖)

variable {p γ s u u₀ R : ℝ} {N : Bool} {i j : ℕ} {x v z : Vel} {g : ℝ → ℝ}

/-- Nonnegativity of the local term. -/
theorem localPart_nonneg (p γ s : ℝ) (N : Bool) (hR : 0 ≤ R) (v z : Vel) :
    0 ≤ localPart p γ s N R v z :=
  mul_nonneg (nearCoeff_pos _ _ _ _ hR).le (localPower_nonneg _ _ _)

/-- Nonnegativity of the local cost. -/
theorem localCost_nonneg (p γ s : ℝ) (N : Bool) (hR : 0 ≤ R) :
    0 ≤ localCost p γ s N R :=
  mul_nonneg (nearCoeff_pos _ _ _ _ hR).le (integral_nonneg (localPower_nonneg _ _))

/-- Integrability of the translated local term. -/
theorem integrable_localPart (p s : ℝ) (N : Bool) (hγ : -3 < γ) (R : ℝ) (v : Vel) :
    Integrable (localPart p γ s N R v) :=
  ((integrable_localPower hγ R).comp_sub_right v).const_mul _

/-- Exact integral of the translated local term. -/
theorem integral_localPart (p γ s : ℝ) (N : Bool) (R : ℝ) (v : Vel) :
    (∫ z, localPart p γ s N R v z) = localCost p γ s N R := by
  unfold localPart localCost
  rw [integral_const_mul, integral_sub_right_eq_self]

/-- The local estimate for the joint term as a pointwise domination. -/
theorem joint_le_localPart (hp : Parameters p γ s N) (hij : i + j ≤ k p γ s)
    (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ R) (t : ℝ) (x : Vel) :
    joint p γ s N i j t x v z ≤ localPart p γ s N R v z := by
  have h : z - v ∈ ball (0 : Vel) (R + 2) :=
    mem_ball_zero_iff.mpr (by linarith [norm_sub_le z v])
  rw [localPart, localPower, indicator_of_mem h]
  exact joint_near hp hij hv hz t x

/-- A radial estimate on the exterior yields a majorant on the whole space. -/
theorem joint_le_combine (hp : Parameters p γ s N) (hij : i + j ≤ k p γ s)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hR : 4 ≤ R) (u : ℝ)
    (hg : ∀ r > R, tailProfile p γ s N i u r ≤ g r) (z : Vel) :
    joint p γ s N i j (1 - u) x v z ≤ combine p γ s N R v g z := by
  unfold combine
  by_cases hz : z ∈ exterior R
  · rw [indicator_of_mem hz]
    have h := joint_tail hp hij hx hv (hR.trans (show R < ‖z‖ from hz).le) u
    exact h.trans (le_add_of_nonneg_of_le (localPart_nonneg _ _ _ _ (by linarith) _ _)
      (mul_le_mul_of_nonneg_left (hg _ hz) (tailCoeff_pos _ _ _ _).le))
  · rw [indicator_of_notMem hz, mul_zero, add_zero]
    exact joint_le_localPart hp hij hv (not_lt.mp hz) _ _

/-- Integrability of the combined majorant. -/
theorem integrable_combine (hp : Parameters p γ s N) (v : Vel)
    (hg : IntegrableOn (fun z : Vel => g ‖z‖) (exterior R)) :
    Integrable (combine p γ s N R v g) :=
  (integrable_localPart p s N hp.γ_gt R v).add
    (((integrable_indicator_iff (measurableSet_exterior R)).mpr hg).const_mul _)

/-- Separation of the two integrals. -/
theorem integral_combine (hp : Parameters p γ s N) (v : Vel)
    (hg : IntegrableOn (fun z : Vel => g ‖z‖) (exterior R)) :
    (∫ z, combine p γ s N R v g z) = cost p γ s N R g := by
  unfold combine cost
  rw [integral_add (integrable_localPart p s N hp.γ_gt R v)
    (((integrable_indicator_iff (measurableSet_exterior R)).mpr hg).const_mul _),
    integral_localPart, integral_const_mul, integral_indicator (measurableSet_exterior R)]

/-- The profile giving uniform integrability away from the focusing time. -/
def damped (p γ s : ℝ) (N : Bool) (u : ℝ) : ℝ → ℝ :=
  radialKernel (alpha p γ s - 2) (nu N s) (m p) u

/-- Time-independent profile for terms with a derivative on the slow factor. -/
def remainder (p γ s : ℝ) (N : Bool) (i : ℕ) (r : ℝ) : ℝ :=
  r ^ (alpha p γ s - 3 - min (i : ℝ) p) * Real.log r ^ nu N s

/-- Local time domination for the normalised product. -/
theorem joint_le_damped (hp : Parameters p γ s N) (hij : i + j ≤ k p γ s)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hR : 4 ≤ R)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (z : Vel) :
    joint p γ s N i j (1 - u) x v z ≤ combine p γ s N R v (damped p γ s N u₀) z :=
  joint_le_combine hp hij hx hv hR u (fun _ hr =>
    tailProfile_le_kernel (by linarith [hp.p_gt]) _ _ _ i hu₀ hu (by linarith)) z

/-- A stronger time-independent bound for positive slow derivative order. -/
theorem joint_le_remainder (hp : Parameters p γ s N) (hij : i + j ≤ k p γ s)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hR : 4 ≤ R) (u : ℝ) (z : Vel) :
    joint p γ s N i j (1 - u) x v z ≤ combine p γ s N R v (remainder p γ s N i) z :=
  joint_le_combine hp hij hx hv hR u (fun _ hr =>
    tailProfile_le_power (by linarith [hp.p_gt]) _ _ _ i u (by linarith)) z

/-- Integrable velocity tail whenever the time separation is positive. -/
theorem integrableOn_damped (hp : Parameters p γ s N) (hR : 4 ≤ R) (hu : 0 < u) :
    IntegrableOn (fun z : Vel => damped p γ s N u ‖z‖) (exterior R) :=
  integrableOn_radialKernel_Ioi_space hp.alpha_nonneg
    (show alpha p γ s < m p by unfold m; linarith [hp.p_gt, hp.alpha_lt_one])
    (by linarith) hu _

/-- The positive-order remainder has an integrable time-independent bound. -/
theorem integrableOn_remainder (hp : Parameters p γ s N) (hR : 4 ≤ R) (hi : 1 ≤ i) :
    IntegrableOn (fun z : Vel => remainder p γ s N i ‖z‖) (exterior R) :=
  integrableOn_slow_error_space hp.alpha_lt_one (by linarith [hp.p_gt])
    (by linarith) hi _

/-- The lower comparison integrand, extended by zero outside the annulus. -/
def lowerRing (p γ s : ℝ) (N : Bool) (R u : ℝ) : Vel → ℝ :=
  (annulus R u).indicator (fun z => radialWeight (alpha p γ s - 2) (nu N s) ‖z‖)

/-- Integrability of the comparison on the annulus. -/
theorem integrable_lowerRing (p γ s : ℝ) (N : Bool) (hR : 4 ≤ R) (u : ℝ) :
    Integrable (lowerRing p γ s N R u) :=
  (integrable_indicator_iff (measurableSet_annulus R u)).mpr
    (integrableOn_radialWeight_Ioc_space _ _ (by linarith) _)

open scoped Topology

/-- Lower contribution of the annulus and upper cost of the full damped
majorant. The constants and time neighbourhood are uniform in x and v. -/
theorem integrated_comparison (hp : Parameters p γ s N) (hR : 4 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      c * rate (alpha p γ s) (nu N s) u ≤ (∫ z, lowerRing p γ s N R u z) ∧
      cost p γ s N R (damped p γ s N u) ≤ C * rate (alpha p γ s) (nu N s) u := by
  have hR' : 1 ≤ R := by linarith
  have hm : 1 < m p := by unfold m; linarith [hp.p_gt]
  obtain ⟨c, _, hc, _, h₁⟩ := radialWeight_comparison_space hp.alpha_nonneg hR' (nu N s)
  obtain ⟨_, C, _, hC, h₂⟩ := radialKernel_comparison_space hp.alpha_nonneg hp.alpha_lt_one
    hm hR' (nu N s)
  have h₀ := localCost_nonneg p γ s N (zero_le_one.trans hR')
  have hT := tailCoeff_pos p γ s N
  refine ⟨c, localCost p γ s N R + tailCoeff p γ s N * C, hc, by positivity, ?_⟩
  filter_upwards [h₁, h₂, (rate_tendsto_atTop (alpha p γ s) (nu N s)).eventually
    (eventually_ge_atTop 1)] with u hu hv hu'
  constructor
  · rw [lowerRing, integral_indicator (measurableSet_annulus R u)]
    exact hu.1
  · rw [add_mul, mul_assoc (tailCoeff p γ s N)]
    exact add_le_add (le_mul_of_one_le_right h₀ hu') (mul_le_mul_of_nonneg_left hv.2 hT.le)

end Boltzmann.Fast
