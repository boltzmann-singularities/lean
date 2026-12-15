module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Transverse

/-!
# Derivatives of the axial factor

The axial weight in (3.4), `eq:pulse`, has a variable direction and
a large scale $B$. As for the transverse weight, the local model keeps
the full weight. The reciprocal scale appears as a bounded coefficient.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Axial coordinate divided by its natural scale. -/
def axialCoord (n : ℕ) (p : Phase) := axial p.2 p.1 / axialScale n

/-- The axial factor of the original algebraic weight. -/
def axialWeight (n : ℕ) (p : Phase) : ℝ := ((1 + (axialCoord n p)^2)^12)⁻¹

/-- Bounded coefficients of the normalised axial denominator. -/
def axialData (n : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((1+t^2)⁻¹,(1+t^2)⁻¹*t,(axialScale n)⁻¹)

/-- The axial parameters are uniformly bounded. -/
theorem axialData_le (n : ℕ) (t : ℝ) : ‖axialData n t‖ ≤ 4 := by
  have hp := axialScale_pos n
  simp only [axialData,Prod.norm_def,norm_mul,Real.norm_of_nonneg (by positivity :
    0 ≤ (1+t^2)⁻¹),Real.norm_of_nonneg (by positivity : 0 ≤ (axialScale n)⁻¹)]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))).trans (by norm_num)
  · rw [inv_mul_le_iff₀ (by positivity),Real.norm_eq_abs]
    nlinarith [sq_nonneg (|t|-1),sq_abs t]
  · exact (inv_le_one_of_one_le₀ (one_le_axialScale n)).trans (by norm_num)

/-- Normalised axial denominator on the increment space. -/
def axialDen (g : Geometry) (a : ℝ × ℝ × ℝ) (q : Phase) : ℝ :=
  1 - a.1 + a.1 * (‖direction g q‖^2 + (a.2.2 * along g q)^2) +
    2 * a.2.1 * (a.2.2 * along g q)

/-- Smooth model of the ratio of axial weights. -/
def axialModel (x : (Geometry × (ℝ × ℝ × ℝ)) × Phase) : ℝ :=
  (‖direction x.1.1 x.2‖^2)^12 * inverse12 (axialDen x.1.1 x.1.2 x.2)

private theorem axial_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Geometry} {a : E → ℝ × ℝ × ℝ} {q : E → Phase}
    (hg : ContDiff ℝ ∞ g) (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun x => axialModel ((g x,a x),q x)) := by
  have hd : ContDiff ℝ ∞ (fun x => direction (g x) (q x)) := direction_smooth.comp (hg.prodMk hq)
  have hi : ContDiff ℝ ∞ (fun x => along (g x) (q x)) :=
    (hg.fst.snd.inner ℝ hq.snd).add (hg.snd.snd.mul (hq.fst.inner ℝ hd))
  have hc : ContDiff ℝ ∞ (fun x => axialDen (g x) (a x) (q x)) :=
    ((contDiff_const.sub ha.fst).add
      (ha.fst.mul ((hd.norm_sq ℝ).add ((ha.snd.snd.mul hi).pow 2)))).add
      ((contDiff_const.mul ha.snd.fst).mul (ha.snd.snd.mul hi))
  exact ((hd.norm_sq ℝ).pow 12).mul (inverse12_smooth.comp hc)

/-- Smoothness of the axial model on the parameter space. -/
theorem axialModel_smooth : ContDiff ℝ ∞ axialModel :=
  axial_smooth contDiff_fst.fst contDiff_fst.snd contDiff_snd

private theorem axial_expansion (g : Geometry) (q : Phase) (n : ℕ) (t : ℝ) :
    axialDen g (axialData n t) q =
      (‖direction g q‖^2 + (t + along g q / axialScale n)^2) / (1+t^2) := by
  simp only [axialDen,axialData,div_eq_inv_mul]
  have h : 0 < 1 + t^2 := by positivity
  field_simp
  ring

variable {n : ℕ} {p : Phase}

private theorem axial_eq (h : speed n/2 ≤ ‖p.2‖) (q : Phase) :
    axialDen (geometry n p) (axialData n (axialCoord n p)) q =
      ‖shifted n p q‖^2 * (1+(axialCoord n (vary n p q))^2) / (1+(axialCoord n p)^2) := by
  have ha : axialCoord n p + along (geometry n p) q / axialScale n =
      axialCoord n (vary n p q) * ‖shifted n p q‖ := by
    rw [axialCoord,axialCoord,← add_div,← inner_unit,← along_eq,
      inner_axial,axial_shifted h,div_mul_eq_mul_div]
  rw [axial_expansion,ha,mul_pow]
  change (‖shifted n p q‖^2 + _) / _ = _
  ring

/-- Bounds for the derivatives of the axial factor, uniformly in the
large parameter $B$ and the initial position. -/
theorem axial_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ p : Phase, speed n / 2 ≤ ‖p.2‖ →
      Bound m (axialWeight n ∘ vary n p) (C * axialWeight n p) := by
  obtain ⟨C,hC,hc⟩ := Bound.model axialModel_smooth m
  refine ⟨C,hC,fun n p h => ?_⟩
  let g := geometry n p
  let u := axialData n (axialCoord n p)
  have hd : Continuous (axialDen g u) := by
    unfold axialDen along direction
    fun_prop
  have h0 : axialDen g u 0 = 1 := by
    rw [axial_eq h]
    simp only [shifted,Prod.snd_zero,smul_zero,add_zero,unit_norm h,one_pow,one_mul,
      vary,map_zero]
    exact div_self (by positivity)
  refine hc (g,u) (by rw [Prod.norm_def]; exact max_le (geometry_le h) (axialData_le _ _))
    _ _ (by unfold axialWeight; positivity) ?_
  filter_upwards [inverse12_eventually hd h0,shifted_ne h] with q hi hq
  exact factor_identity (by positivity) (by positivity) (pow_pos hq 2) (axial_eq h q) hi

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
