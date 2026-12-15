module

public import BoltzmannBlowup.Fluid.Lift.Schwartz

/-!
# The time average of a spatial and velocity amplitude

In §3, `sec:inverse`, `eq:lift` and `eq:liftdecay`, a separated Fourier
amplitude can be integrated first in temporal frequency. We work directly
with the resulting time `average`. Its pullback by a joint linear perturbation
is treated at the same time as the original amplitude in `average_deriv`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

/-- Transport followed by the velocity rescaling. -/
def shear (K t : ℝ) : Phase →L[ℝ] Phase :=
  let X := ContinuousLinearMap.fst ℝ Vel Vel
  let V := ContinuousLinearMap.snd ℝ Vel Vel
  (X - t • V).prod (K⁻¹ • V)

/-- Explicit formula for the shear. -/
theorem shear_apply (K t : ℝ) (p : Phase) :
    shear K t p = (p.1 - t • p.2, K⁻¹ • p.2) := rfl

/-- The shear grows at most linearly in time. -/
theorem norm_shear {K : ℝ} (hK : 1 ≤ K) (t : ℝ) :
    ‖shear K t‖ ≤ 1 + ‖t‖ := by
  have hp := zero_lt_one.trans_le hK
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [shear_apply, Prod.norm_def, add_mul, one_mul]
  refine max_le ((norm_sub_le _ _).trans ?_) ?_
  · rw [norm_smul]
    exact add_le_add (norm_fst_le p) (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg t))
  · rw [norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹)]
    exact ((mul_le_of_le_one_left (norm_nonneg p.2)
      (inv_le_one_of_one_le₀ hK)).trans (norm_snd_le p)).trans (le_add_of_nonneg_right (by positivity))

/-- Integrand of the physical-time version of the right inverse. -/
def term (φ : 𝓢(ℝ, ℝ)) (H : 𝓢(Phase, ℝ)) (K t : ℝ) (p : Phase) : ℝ :=
  φ t * H (shear K t p)

/-- The shell average, prior to choosing the amplitude by the inverse moment conditions. -/
def average (φ : 𝓢(ℝ, ℝ)) (H : 𝓢(Phase, ℝ)) (K : ℝ) (p : Phase) : ℝ :=
  (K⁻¹)^3 * ∫ t, term φ H K t p

variable (φ : 𝓢(ℝ, ℝ)) (H : 𝓢(Phase, ℝ)) {K : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm of the derivative in an arbitrary linear family of perturbations. -/
theorem term_deriv (K t : ℝ) (p : Phase) (T : E →L[ℝ] Phase) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun u => term φ H K t (p + T u)) x‖ ≤
      ‖φ t‖ * (‖iteratedFDeriv ℝ j H (shear K t (p + T x))‖ * ‖(shear K t).comp T‖ ^ j) := by
  simp only [term, map_add, ← ContinuousLinearMap.comp_apply (shear K t) T]
  let L := (shear K t).comp T
  let w := shear K t p
  have hd : ContDiff ℝ ∞ (fun u => H (w + L u)) := by fun_prop
  change ‖iteratedFDeriv ℝ j (fun u => φ t • H (w + L u)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hd.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_affine H L w x j) (norm_nonneg _)

private theorem average_param (hK : 1 ≤ K) (p : Phase) (T : E →L[ℝ] Phase) :
    ContDiff ℝ ∞ (fun u => ∫ t, term φ H K t (p + T u)) ∧
    ∀ (n : ℕ) x, iteratedFDeriv ℝ n (fun u => ∫ t, term φ H K t (p + T u)) x =
      ∫ t, iteratedFDeriv ℝ n (fun u => term φ H K t (p + T u)) x := by
  refine smooth_integral (fun t u => term φ H K t (p + T u)) ?_ ?_
  · simp only [term, shear_apply]
    fun_prop
  intro n
  obtain ⟨C, hC, he⟩ := H.decay 0 n
  simp only [pow_zero, one_mul] at he
  refine ⟨_, (time_integrable φ n).mul_const (C * ‖T‖^n), fun t x => ?_⟩
  refine (term_deriv φ H K t p T x n).trans ?_
  have h : ‖(shear K t).comp T‖ ≤ (1 + ‖t‖) * ‖T‖ :=
    ((shear K t).opNorm_comp_le T).trans (mul_le_mul_of_nonneg_right (norm_shear hK t) (norm_nonneg _))
  calc
    _ ≤ ‖φ t‖ * (C * ((1 + ‖t‖) * ‖T‖)^n) := by
      gcongr
      exact he _
    _ = _ := by rw [mul_pow]; ring

/-- All ordinary derivatives of the phase average exist and are continuous. -/
theorem average_smooth (hK : 1 ≤ K) : ContDiff ℝ ∞ (average φ H K) := by
  have h := (average_param φ H hK 0 (ContinuousLinearMap.id ℝ Phase)).1
  simp only [ContinuousLinearMap.id_apply, zero_add] at h
  exact h.const_smul ((K⁻¹)^3)

/-- Differentiating a linear perturbation of the phase average at its centre. -/
theorem average_deriv (hK : 1 ≤ K) (p : Phase) (T : E →L[ℝ] Phase) (j : ℕ) :
    iteratedFDeriv ℝ j (fun u => average φ H K (p + T u)) 0 =
      (K⁻¹)^3 • ∫ t, iteratedFDeriv ℝ j (fun u => term φ H K t (p + T u)) 0 := by
  obtain ⟨hs, hd⟩ := average_param φ H hK p T
  unfold average
  simp only [← smul_eq_mul]
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by exact_mod_cast le_top)).contDiffAt, hd]

/-- Localisation assumption on the fixed-scale amplitude. -/
def Shell (H : 𝓢(Phase, ℝ)) : Prop :=
  ∀ p : Phase, H p ≠ 0 → 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3

/-- The average is localised in the specified velocity shell. -/
theorem average_support (hH : Shell H) (hK : 1 ≤ K) (p : Phase)
    (h : average φ H K p ≠ 0) : K ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3*K := by
  have hp := zero_lt_one.trans_le hK
  by_contra hc
  apply h
  have he (t : ℝ) : H (shear K t p) = 0 := by
    by_contra hn
    have hb := hH _ hn
    simp only [shear_apply, norm_smul_of_nonneg (inv_nonneg.mpr hp.le)] at hb
    rw [← div_eq_inv_mul, le_div_iff₀ hp, one_mul, div_le_iff₀ hp] at hb
    exact hc hb
  simp only [average, term, he, mul_zero, integral_zero]

end BoltzmannBlowup.Fluid.Lift
