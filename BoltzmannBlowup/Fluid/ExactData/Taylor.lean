module

public import BoltzmannBlowup.Fluid.ExactData.Jets
public import BoltzmannBlowup.Fluid.Expansion.Multiplication

/-!
# A uniform Taylor estimate for the exact fluctuation

For §2 (`eq:approx`), the second derivative in the expansion
parameter of each spatial jet decays faster than any polynomial
in the phase variables. The mean-value theorem gives a uniform
weighted estimate for the divided increment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open BoltzmannBlowup.Fluid.Regular
open scoped SchwartzMap

/-- Scalar estimate for a first divided difference with a bounded
second derivative on the positive segment. -/
theorem difference_bound {f g h : ℝ → ℝ} {C ε : ℝ} (he : 0 < ε) (hC : 0 ≤ C)
    (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (h s) s)
    (hb : ∀ s, |h s| ≤ C) (hz : f 0 = 0) :
    |ε⁻¹ * f ε - g 0| ≤ C * ε := by
  have hd : Differentiable ℝ f := fun s => (hf s).differentiableAt
  obtain ⟨s,hs,hfg⟩ := exists_deriv_eq_slope f he hd.continuous.continuousOn
    hd.differentiableOn
  rw [(hf s).deriv,hz,sub_zero,sub_zero,div_eq_inv_mul] at hfg
  rw [← hfg]
  have hh := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => by rw [Real.norm_eq_abs]; exact hb t)
    (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hs.1] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hs.2.le hC)

/-- All spatial jets of a difference of two slices can be expressed
as differences of slices of the joint spatial jets. -/
theorem difference_jet (F G : 𝓢(Domain,ℝ)) (l : List (Fin 3)) (c s t a : ℝ) (x v : Vel) :
    xDeriv l (fun y => c * F (point s a y v) - G (point t a y v)) x =
      c * jet l F (point s a x v) - jet l G (point t a x v) := by
  have hf : ContDiff ℝ ∞ (fun y => F (point s a y v)) := by unfold point; fun_prop
  have hg : ContDiff ℝ ∞ (fun y => G (point t a y v)) := by unfold point; fun_prop
  rw [show (fun y => c * F (point s a y v) - G (point t a y v)) =
      (fun y => c * F (point s a y v) + (-1:ℝ) * G (point t a y v)) by
        funext y; rw [neg_one_mul,sub_eq_add_neg],
    Expansion.coordinate_add (contDiff_const.mul hf) (contDiff_const.mul hg),
    Expansion.coordinate_scale hf,Expansion.coordinate_scale hg,jet_apply,jet_apply]
  simp only [neg_one_mul,sub_eq_add_neg]

/-- Restrict the zeroth Schwartz seminorm with four powers of the
phase variables, keeping both parameters uniform. -/
theorem decay_four (F : 𝓢(Domain,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s a (z : Phase),
      |F (point s a z.1 z.2)| ≤ C / (1+‖z‖)^4 := by
  obtain ⟨C,hC,h⟩ := uniform_decay F 0 4
  refine ⟨C,hC,fun s a z => ?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h s a z

variable {u : Vel → Vel} {ψ : Vel → ℝ} {r a ε : ℝ} {F : 𝓢(Domain,ℝ)}

/-- Exact formula for a spatial jet of the discrepancy. -/
theorem Extension.error_jet (h : Extension u ψ r F) (he : |ε| ≤ r) (ha : |a| ≤ 1)
    (l : List (Fin 3)) (z : Phase) :
    xJet l (fun x v => datum ε u ψ a x v - sqrtM v * Expansion.lead (u x) (a*ψ x) v)
        z.1 z.2 =
      ε⁻¹ * jet l F (point ε a z.1 z.2) -
        directional e (jet l F) (point 0 a z.1 z.2) := by
  simp only [xJet,ExactData.datum_eq,← h.eq ε a he ha,← h.first ha]
  rw [difference_jet,parameter_jet]

/-- A uniform pointwise error of order ε for each derivative word,
with integrable square after division by ε. -/
theorem Extension.error_bound (h : Extension u ψ r F) (l : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε a, 0 < ε → ε ≤ r → |a| ≤ 1 → ∀ z : Phase,
      |xJet l (fun x v => datum ε u ψ a x v - sqrtM v * Expansion.lead (u x) (a*ψ x) v)
        z.1 z.2| ≤ C / (1+‖z‖)^4 * ε := by
  obtain ⟨C,hC,hc⟩ := decay_four (directional e (directional e (jet l F)))
  refine ⟨C,hC,fun ε a he hr ha z => ?_⟩
  rw [h.error_jet (by rwa [abs_of_pos he]) ha]
  exact difference_bound he (by positivity)
    (fun s => deriv_parameter (jet l F) s a z.1 z.2)
    (fun s => deriv_parameter (directional e (jet l F)) s a z.1 z.2)
    (fun s => hc s a z) (h.jet_zero ha l z.1 z.2)


end BoltzmannBlowup.Fluid.Thermal.ExactData
