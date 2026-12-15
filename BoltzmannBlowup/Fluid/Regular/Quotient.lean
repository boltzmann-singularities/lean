module

public import BoltzmannBlowup.Fluid.Regular.Continuation
public import BoltzmannBlowup.Fluid.Regular.VelocityEstimate

/-!
# Physical coordinates and the continuation estimate

The velocity estimate for `sec:regular` bounds the supremum of the full
quotient by the square root Maxwellian from the spatially uniform
velocity L² estimate on its fluctuation. The physical fields below use
the inverse transport shear.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Regular

/-- Backward shear from the current point to the initial time. -/
def back (ε t : ℝ) (z : Phase) : Phase := (freeX ε (-t) z.1 z.2,z.2)

/-- The quotient by the square root Maxwellian in physical coordinates. -/
def quotient (ε : ℝ) (H : Material) : Gas := fun t x v => H t (back ε t (x,v))

/-- The regular density in physical coordinates. -/
def physical (ε : ℝ) (H : Material) : Gas := fun t x v => sqrtM v * quotient ε H t x v

/-- The fluctuation variable of the hydrodynamic expansion. -/
def fluctuation (ε : ℝ) (H : Material) : Gas :=
  fun t x v => ε⁻¹ * (quotient ε H t x v - sqrtM v)

/-- Initial data for the quotient equation. -/
def start (ε : ℝ) (d : Vel → Vel → ℝ) (z : Phase) := sqrtM z.2 + ε * d z.1 z.2

variable {ε S B C D : ℝ} {d : Phase → ℝ} {H : Material}

/-- Pullback along a free characteristic recovers the material field. -/
theorem quotient_line (ε : ℝ) (H : Material) (t : ℝ) (y v : Vel) :
    quotient ε H t (freeX ε t y v) v = H t (y,v) := by
  simp only [quotient,back,freeX_undo]

/-- The quotient is the sum of its equilibrium and its fluctuation. -/
theorem quotient_expand (hε : 0 < ε) (H : Material) (t : ℝ) (x v : Vel) :
    quotient ε H t x v = sqrtM v + ε * fluctuation ε H t x v := by
  rw [fluctuation,mul_inv_cancel_left₀ hε.ne',add_sub_cancel]

/-- The decomposition used for entropy, current and density. -/
theorem physical_expand (hε : 0 < ε) (H : Material) (t : ℝ) (x v : Vel) :
    physical ε H t x v = M v + ε * sqrtM v * fluctuation ε H t x v := by
  rw [physical,quotient_expand hε,← sqrtM_sq]
  ring

/-- The material initial value matches the prepared fluctuation. -/
theorem fluctuation_initial {u : Vel → Vel → ℝ} (hε : 0 < ε) (h : H 0 = start ε u) :
    fluctuation ε H 0 = u := by
  funext x v
  simp only [fluctuation,quotient,h,back,freeX,start,neg_zero,zero_div,zero_smul,add_zero,
    add_sub_cancel_left,inv_mul_cancel_left₀ hε.ne']

/-- A bound on the L² norm of the fluctuation bounds that of the quotient. -/
theorem quotient_square (hε : 0 < ε) (H : Material) (t : ℝ) (x : Vel)
    (hc : Continuous (quotient ε H t x))
    (hi : Integrable (fun v => fluctuation ε H t x v ^ 2))
    (hb : (∫ v, fluctuation ε H t x v ^ 2) ≤ C) :
    Integrable (fun v => quotient ε H t x v ^ 2) ∧
      (∫ v, quotient ε H t x v ^ 2) ≤ 2 + 2*ε^2*C := by
  have h₁ := integrable_M.const_mul (2:ℝ)
  have h₂ := hi.const_mul (2*ε^2)
  have h (v : Vel) : ‖quotient ε H t x v ^ 2‖ ≤
      2 * M v + 2 * ε^2 * fluctuation ε H t x v ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _),quotient_expand hε,← sqrtM_sq]
    nlinarith only [sq_nonneg (sqrtM v - ε * fluctuation ε H t x v)]
  refine ⟨(h₁.add h₂).mono' (hc.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall h),?_⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h₁.add h₂) (Filter.Eventually.of_forall h)).trans ?_
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul,integral_M,mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _

/-- Time growth rate depending only on the fluctuation energy. -/
def growthRate (ε C : ℝ) : ℝ := ε⁻¹ ^ 2 * (2 + 5 * (2 + 2*ε^2*C))

/-- Nonnegativity of the time growth rate. -/
theorem growthRate_nonneg (ε : ℝ) (hC : 0 ≤ C) : 0 ≤ growthRate ε C := by
  unfold growthRate
  positivity

/-- Once the energy bound is known the source grows only linearly in the
uniform bound on the material field. -/
theorem Mild.linear_source (h : Mild ε S B d H) (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 S)
    (hD : 0 ≤ D) (hb : ∀ w, |H t w| ≤ D)
    (he : ∀ x, Integrable (fun v => fluctuation ε H t x v ^ 2) ∧
      (∫ v, fluctuation ε H t x v ^ 2) ≤ C) (z : Phase) :
    |source ε t (H t) z| ≤ growthRate ε C * D := by
  let x := freeX ε t z.1 z.2
  have hc : Continuous (quotient ε H t x) :=
    continuous_fibre (continuous_slice h.cont ht) ε t z
  obtain ⟨hi,hq⟩ := quotient_square hε H t x hc (he x).1 (he x).2
  have h' : ∀ v, |quotient ε H t x v| ≤ D := fun _ => hb _
  rw [source,abs_mul,abs_of_nonneg (sq_nonneg _), growthRate,mul_assoc,mul_comm _ D]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (gamma_self_linear hc h' hi z.2).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hq (by norm_num)) _) hD)

/-- Energy continuation bound for a solution on any closed subinterval.
The right hand side is independent of the initial a priori supremum B. -/
theorem Mild.bound_of_energy (h : Mild ε S B d H) (hε : 0 < ε)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : ∀ z, |d z| ≤ D)
    (he : ∀ t ∈ Icc 0 S, ∀ x, Integrable (fun v => fluctuation ε H t x v ^ 2) ∧
      (∫ v, fluctuation ε H t x v ^ 2) ≤ C) :
    ∀ t ∈ Icc 0 S, ∀ z, |H t z| ≤ 2 * D * Real.exp (2 * growthRate ε C * S) := by
  have h₀ : ∀ t ∈ Icc 0 S, ∀ z,
      |H t z| ≤ (2 * D + 0) * Real.exp (2 * growthRate ε C * S) := by
    refine absorb_bound (F := fun s w => |H s w|) hD le_rfl (growthRate_nonneg ε hC)
      ⟨B,hB,h.bound⟩ ?_
    intro R hR hr t ht z
    rw [h.equation t ht z,add_zero]
    refine (abs_add_le _ _).trans (add_le_add (hd z) (integral_exp_bound hR ht.1 ?_))
    intro s hs
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    exact h.linear_source hε hs' (by positivity) (hr s hs') (he s hs') z
  simpa only [add_zero] using h₀

end BoltzmannBlowup.Fluid.Regular
