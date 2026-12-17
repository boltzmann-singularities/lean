module

public import Boltzmann.Data.Povzner.RealAzimuth
public import Boltzmann.Angular.Regularisation

/-!
# The angular Povzner estimate for every real b > 2

This proves both assertions about the averaged increment in §5,
`eq:mom` (5.1). The estimate `mean_abs_angle` uses the physical angle θ.
In `separated`, a single threshold works for every angle, every angular
law with finite second moment and every translation and dilation.
`meanJump_H_abs` and `angularJump_H_nonpos` specialise these statements
to the transported spatial bracket and the regularisations of §4.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open Set Filter MeasureTheory
open scoped Real

namespace RealMoment

/-- Constant in the absolute estimate, depending only on the moment order. -/
def bound (b : ℝ) : ℝ := b / 2 + 32 * taylorConst (b / 2)

variable {b : ℝ}

/-- Positivity of the absolute estimate constant. -/
theorem bound_pos (hb : 2 < b) : 0 < bound b := by
  have hq : 1 < b / 2 := by linarith
  exact add_pos (zero_lt_one.trans hq) (mul_pos (by norm_num) (taylorConst_pos hq))

/-- The absolute mean increment of the ordered pair is bounded by a
multiple of the mixing fraction times the larger moment. -/
theorem mean_abs (hb : 2 < b) (x v w : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) :
    |meanJump (weight b x τ) v w ρ| ≤ fraction ρ * (bound b * weight b x τ v) := by
  obtain ⟨hl, hu⟩ := mean_bounds hb x v w τ ρ hvw
  obtain ⟨ha, ha', _⟩ := fraction_bounds ρ
  have hq : 1 < b / 2 := by linarith
  have hc := taylorConst_pos hq
  have hr := ratio_mem hvw
  have hv : 0 ≤ weight b x τ v := Real.rpow_nonneg (bracket_pos _).le _
  have he : 32 * taylorConst (b / 2) ≤ bound b :=
    le_add_of_nonneg_left (zero_le_one.trans hq.le)
  rw [abs_le]
  constructor
  · refine le_trans (neg_le_neg ?_) hl
    rw [mul_comm (b / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hv) ha
  · refine hu.trans ?_
    have ht := (upper_le hq hr.1.le hr.2).trans he
    rw [← mul_assoc (fraction ρ) (bound b)]
    have h₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg ha (sub_nonneg.mpr ha'))
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ha (sub_le_self 1 ha)) (bound_pos hb).le
    exact mul_le_mul_of_nonneg_right (h₁.trans h₂) hv

/-- Exact relation between the mixing fraction and the physical angle. -/
theorem fraction_angle {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) :
    fraction (rho θ) = Real.sin (θ / 2) ^ 2 := by
  have he := angle_rho hθ
  unfold angle at he
  rw [show θ / 2 = Real.arctan (rho θ) by linarith, Real.sin_arctan, div_pow,
    Real.sq_sqrt (by positivity), fraction]

/-- The quadratic bound in the original physical angle, before any
integration in the angular law. -/
theorem mean_abs_angle (hb : 2 < b) (x v w : Vel) (τ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) :
    |meanJump (weight b x τ) v w (rho θ)| ≤
      (θ / 2) ^ 2 * (bound b * weight b x τ v) := by
  have hv : 0 ≤ weight b x τ v := Real.rpow_nonneg (bracket_pos _).le _
  apply (mean_abs hb x v w τ _ hvw).trans
  rw [fraction_angle hθ]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr Real.abs_sin_le_abs)
    (mul_nonneg (bound_pos hb).le hv)

/-- Absolute convergence for arbitrary angular laws with finite second
moment in the half-angle tangent. -/
theorem integrable_mean (hb : 2 < b) (x v w : Vel) (τ : ℝ) {μ : Measure ℝ}
    (hμ : Integrable (fun ρ : ℝ => ρ ^ 2) μ) :
    Integrable (meanJump (weight b x τ) v w) μ := by
  have hv : 0 ≤ weight b x τ v := Real.rpow_nonneg (bracket_pos _).le _
  have hw : 0 ≤ weight b x τ w := Real.rpow_nonneg (bracket_pos _).le _
  have hc := bound_pos hb
  refine (hμ.mul_const (bound b * (weight b x τ v + weight b x τ w))).mono'
    (measurable_meanJump (continuous_weight b x τ) v w).aestronglyMeasurable ?_
  filter_upwards with ρ
  rw [Real.norm_eq_abs]
  rcases le_total (gauge x τ w) (gauge x τ v) with h | h
  · exact (mean_abs hb x v w τ ρ h).trans (mul_le_mul (fraction_bounds ρ).2.2
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) hc.le) (by positivity) (sq_nonneg _))
  rw [meanJump_swap _ w v]
  exact (mean_abs hb x w v τ ρ h).trans (mul_le_mul (fraction_bounds ρ).2.2
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) hc.le) (by positivity) (sq_nonneg _))

/-- A strict angular loss at separated scales, with a common threshold
for the whole class of angular measures. Integrability is included in
the conclusion for each such measure. -/
theorem separated (hb : 2 < b) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ (x v w : Vel) (τ : ℝ),
      gauge x τ w ^ 2 ≤ η * gauge x τ v ^ 2 →
      (∀ ρ : ℝ, meanJump (weight b x τ) v w ρ ≤
        fraction ρ * (1 - fraction ρ) * (-η) * weight b x τ v) ∧
      ∀ μ : Measure ℝ, Integrable (fun ρ : ℝ => ρ ^ 2) μ →
        Integrable (meanJump (weight b x τ) v w) μ ∧
        angularJump μ (weight b x τ) v w ≤ 0 := by
  obtain ⟨η, hη, ht⟩ := exists_threshold (by linarith : 1 < b / 2)
  refine ⟨η, hη, ?_⟩
  intro x v w τ hgap
  have hv : 0 < gauge x τ v := bracket_pos _
  have hw : 0 < gauge x τ w := bracket_pos _
  have hvw := (sq_le_sq₀ hw.le hv.le).mp
    (hgap.trans (mul_le_of_le_one_left (sq_nonneg _) hη.2))
  have hr : ratio x τ v w ≤ η := (div_le_iff₀ (by positivity)).mpr hgap
  have hc := ht _ ⟨(ratio_mem hvw).1.le, hr⟩
  have hp : 0 ≤ weight b x τ v := Real.rpow_nonneg hv.le _
  have ha (ρ : ℝ) : 0 ≤ fraction ρ * (1 - fraction ρ) :=
    mul_nonneg (fraction_bounds ρ).1 (sub_nonneg.mpr (fraction_bounds ρ).2.1)
  have hs (ρ : ℝ) := (mean_bounds hb x v w τ ρ hvw).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (ha ρ)) hp)
  refine ⟨hs, fun μ hμ => ⟨integrable_mean hb x v w τ hμ, integral_nonpos ?_⟩⟩
  intro ρ
  exact (hs ρ).trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (ha ρ) (neg_nonpos.mpr hη.1.le)) hp)

end RealMoment

/-- The θ² estimate of §5 with precisely the manuscript spatial weight Hᵇ. -/
theorem meanJump_H_abs {b : ℝ} (hb : 2 < b) (t : ℝ) (x v w : Vel)
    (hvw : H t x w ≤ H t x v) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) :
    |meanJump (fun z => H t x z ^ b) v w (rho θ)| ≤
      (θ / 2) ^ 2 * (RealMoment.bound b * H t x v ^ b) :=
  RealMoment.mean_abs_angle hb x v w (1 - t) hvw hθ

/-- Uniform angular sign in §5 for the actual Hᵇ test, with one separation
threshold independent of the angular law, regularisation, time and pair. -/
theorem angularJump_H_nonpos {b : ℝ} (hb : 2 < b) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ {s : ℝ} {N : Bool} (L : AngularLaw s N) (n : ℕ)
      (t : ℝ) (x v w : Vel), H t x w ^ 2 ≤ η * H t x v ^ 2 →
      Integrable (meanJump (fun z => H t x z ^ b) v w) (L.μn n) ∧
        angularJump (L.μn n) (fun z => H t x z ^ b) v w ≤ 0 := by
  obtain ⟨η, hη, h⟩ := RealMoment.separated hb
  exact ⟨η, hη, fun L n t x v w hgap => (h x v w (1 - t) hgap).2
    (L.μn n) (L.integrable_sq.mono_measure (L.μn_le n))⟩

/-- The same angular sign with the velocity test of the Schwartz
corollary in §6. -/
theorem angularJump_V_nonpos {b : ℝ} (hb : 2 < b) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ {s : ℝ} {N : Bool} (L : AngularLaw s N) (n : ℕ)
      (v w : Vel), bracket w ^ 2 ≤ η * bracket v ^ 2 →
      Integrable (meanJump (fun z => bracket z ^ b) v w) (L.μn n) ∧
        angularJump (L.μn n) (fun z => bracket z ^ b) v w ≤ 0 := by
  obtain ⟨η, hη, h⟩ := RealMoment.separated hb
  refine ⟨η, hη, ?_⟩
  intro s N L n v w hgap
  have he := h 0 v w 1
  have hw : RealMoment.weight b 0 1 = fun z => bracket z ^ b := by
    funext z
    rw [RealMoment.weight, gauge_velocity]
  simp only [hw, gauge_velocity] at he
  exact (he hgap).2 (L.μn n) (L.integrable_sq.mono_measure (L.μn_le n))

end Boltzmann.Povzner
