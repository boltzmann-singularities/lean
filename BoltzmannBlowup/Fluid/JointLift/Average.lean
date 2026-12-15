module

public import BoltzmannBlowup.Fluid.JointLift.Projection

/-!
# Differentiating the average of a joint amplitude

In `sec:inverse` the line integral defining the velocity packet may
involve correlated time and space variables. The shear leaves the time
coordinate fixed. Thus the derivative bounds in `eq:liftdecay` require
only the ordinary Schwartz seminorms on the full product.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- A scalar Schwartz function of time, position and scaled velocity. -/
abbrev Amplitude := 𝓢(ℝ × Phase,ℝ)

/-- Velocity localisation at unit scale. -/
def Shell (H : Amplitude) : Prop :=
  ∀ t (p : Phase), H (t,p) ≠ 0 → 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3

/-- Evaluation along the transport line with the velocity rescaled. -/
def term (H : Amplitude) (K t : ℝ) (p : Phase) : ℝ := H (t,shear K t p)

/-- The free-line average with the shell Jacobian. -/
def average (H : Amplitude) (K : ℝ) (p : Phase) :=
  (K⁻¹)^3 * ∫ t : ℝ, term H K t p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Amplitude) {K : ℝ}

private def raised (T : E →L[ℝ] Phase) : E →L[ℝ] ℝ × Phase :=
  (0 : E →L[ℝ] ℝ).prod T

private theorem norm_raised (T : E →L[ℝ] Phase) : ‖raised T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖((0:ℝ),T x)‖ ≤ _
  rw [Prod.norm_def,norm_zero]
  exact max_le (by positivity) (T.le_opNorm x)

/-- The perturbation is differentiated only in the two phase variables. -/
theorem term_deriv (K t : ℝ) (p : Phase) (T : E →L[ℝ] Phase) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun u => term H K t (p + T u)) x‖ ≤
      ‖iteratedFDeriv ℝ j H (t,shear K t (p + T x))‖ * ‖(shear K t).comp T‖^j := by
  let L := (shear K t).comp T
  have e (v : E) : (t,shear K t p) + raised L v = (t,shear K t (p + T v)) := by
    change (t,shear K t p) + ((0:ℝ),shear K t (T v)) = _
    simp
  have h := norm_affine H (raised L) (t,shear K t p) x j
  simp_rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_raised L) j) (norm_nonneg _))

private theorem average_param (hK : 1 ≤ K) (p : Phase) (T : E →L[ℝ] Phase) :
    ContDiff ℝ ∞ (fun u => ∫ t, term H K t (p + T u)) ∧
    ∀ (n : ℕ) x, iteratedFDeriv ℝ n (fun u => ∫ t, term H K t (p + T u)) x =
      ∫ t, iteratedFDeriv ℝ n (fun u => term H K t (p + T u)) x := by
  refine smooth_integral (fun t u => term H K t (p + T u)) ?_ ?_
  · simp only [term,shear_apply]
    fun_prop
  intro n
  obtain ⟨b,hb,he⟩ := time_bound H n
  refine ⟨_,hb.mul_const (‖T‖ ^ n), fun t x => ?_⟩
  have h : ‖(shear K t).comp T‖ ≤ (1 + ‖t‖) * ‖T‖ :=
    ((shear K t).opNorm_comp_le T).trans (mul_le_mul_of_nonneg_right (norm_shear hK t)
      (norm_nonneg _))
  refine (term_deriv H K t p T x n).trans ?_
  calc
    _ ≤ ‖iteratedFDeriv ℝ n H (t,shear K t (p + T x))‖ * ((1 + ‖t‖) * ‖T‖)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h n) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc,mul_comm _ ((1+‖t‖)^n)]
      exact mul_le_mul_of_nonneg_right (he t _) (by positivity)

/-- Smoothness of the averaged density in all phase variables. -/
theorem average_smooth (hK : 1 ≤ K) : ContDiff ℝ ∞ (average H K) := by
  have h := (average_param H hK 0 (ContinuousLinearMap.id ℝ Phase)).1
  simp only [ContinuousLinearMap.id_apply,zero_add] at h
  exact h.const_smul ((K⁻¹)^3)

/-- Differentiation under the free-line integral for a linear perturbation. -/
theorem average_deriv (hK : 1 ≤ K) (p : Phase) (T : E →L[ℝ] Phase) (j : ℕ) :
    iteratedFDeriv ℝ j (fun u => average H K (p + T u)) 0 =
      (K⁻¹)^3 • ∫ t, iteratedFDeriv ℝ j (fun u => term H K t (p + T u)) 0 := by
  obtain ⟨hs,hd⟩ := average_param H hK p T
  simp only [average,← smul_eq_mul]
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by exact_mod_cast le_top)).contDiffAt,hd]

/-- Shell localisation at speed K. -/
theorem average_support (hH : Shell H) (hK : 0 < K) (p : Phase)
    (h : average H K p ≠ 0) : K ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3*K := by
  by_contra hc
  apply h
  have he (t : ℝ) : term H K t p = 0 := by
    by_contra hn
    have hb := hH t (shear K t p) hn
    simp only [shear_apply,norm_smul_of_nonneg (inv_nonneg.mpr hK.le)] at hb
    rw [← div_eq_inv_mul,le_div_iff₀ hK,one_mul,div_le_iff₀ hK] at hb
    exact hc hb
  simp only [average,he,integral_zero,mul_zero]

end BoltzmannBlowup.Fluid.JointLift
