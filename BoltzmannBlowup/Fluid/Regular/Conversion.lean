module

public import BoltzmannBlowup.Fluid.Regular.Quotient
public import Mathlib.Tactic.LinearCombination

/-!
# Recovering the two collision equations

The conjugated equation in `sec:regular` gives both the perturbation
equation used for the energy argument and the original physical equation
`eq:BE`. The change of variables is exact, including the loss term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S B : ℝ} {d : Phase → ℝ} {H : Material}

/-- The fluctuation expansion of the quadratic source. -/
theorem gamma_expand (ε : ℝ) {f : Vel → ℝ} (hc : Continuous f) (hb : ∀ u, |f u| ≤ B)
    (v : Vel) :
    Γ (fun u => sqrtM u + ε * f u) (fun u => sqrtM u + ε * f u) v =
      ε^2 * Γ f f v + 2 * ε * Γ sqrtM f v := by
  obtain ⟨A,_,ha⟩ := sqrtM_bound
  have hi := (integrable_gammaTerm hc hc hb hb v).const_mul (ε^2)
  have hj := (integrable_gammaTerm continuous_sqrtM hc ha hb v).const_mul (2*ε)
  rw [Γ,Γ,Γ,← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
  simp only [gammaTerm,QplusTerm]
  linear_combination sqrtM p.1 * sqrtM_pair v p

/-- The original density and collision source are recovered by multiplying
by the square root Maxwellian at the test velocity. -/
theorem gamma_physical {f : Vel → ℝ} (hc : Continuous f) (hb : ∀ u, |f u| ≤ B) (v : Vel) :
    sqrtM v * Γ f f v = Q (fun u => sqrtM u * f u) (fun u => sqrtM u * f u) v := by
  let F := fun u => sqrtM u * f u
  have hi : Integrable F := by
    refine (integrable_sqrtM.mul_const B).mono'
      (continuous_sqrtM.mul hc).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (sqrtM_pos _)]
    exact mul_le_mul_of_nonneg_left (hb w) (sqrtM_pos _).le
  have hj : Integrable (fun p : CollisionSpace => F p.1) collisionMeasure :=
    hi.comp_fst scattering
  have h₀ : (∫ p : CollisionSpace, F p.1 ∂collisionMeasure) = mass F := by
    change (∫ p : CollisionSpace, F p.1 ∂volume.prod scattering) = mass F
    rw [integral_fun_fst,probReal_univ,one_smul,mass]
  have hq : Qplus F F v = sqrtM v * Γ f f v + F v * mass F := by
    rw [Qplus, Γ,← h₀,← integral_const_mul,← integral_const_mul,
      ← integral_add ((integrable_gammaTerm hc hc hb hb v).const_mul _) (hj.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [gammaTerm_self]
    unfold F QplusTerm
    linear_combination f (postV v p.1 p.2) * f (postW v p.1 p.2) * sqrtM_pair v p
  change _ = Q F F v
  rw [Q,hq]
  ring

/-- Continuity of each quotient velocity slice. -/
theorem Mild.quotient_cont (h : Mild ε S B d H) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    Continuous (quotient ε H t x) := by
  have := continuous_slice h.cont ht
  unfold quotient back freeX
  fun_prop

/-- Continuity of each fluctuation velocity slice. -/
theorem Mild.fluctuation_cont (h : Mild ε S B d H) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    Continuous (fluctuation ε H t x) :=
  continuous_const.mul ((h.quotient_cont ht x).sub continuous_sqrtM)

/-- The fluctuation is bounded when the quotient is bounded, at a fixed
positive Knudsen number. -/
theorem Mild.fluctuation_bound (h : Mild ε S B d H) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x v, |fluctuation ε H t x v| ≤ C := by
  obtain ⟨A,_,ha⟩ := sqrtM_bound
  refine ⟨|ε⁻¹| * (B+A),fun t ht x v => ?_⟩
  rw [fluctuation,abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (h.bound t ht _) (ha _))) (abs_nonneg _)

/-- Characteristic equation for the original density on the full slab. -/
theorem Mild.physical_flow (h : Mild ε S B d H) {t : ℝ} (ht : t ∈ Icc 0 S) (y v : Vel) :
    HasDerivWithinAt (fun s => physical ε H s (freeX ε s y v) v)
      ((ε ^ 2)⁻¹ * Q (physical ε H t (freeX ε t y v)) (physical ε H t (freeX ε t y v)) v)
      (Icc 0 S) t := by
  simp only [physical,quotient_line]
  let x := freeX ε t y v
  have hb : ∀ u, |quotient ε H t x u| ≤ B := fun _ => h.bound _ ht _
  have he : Q (physical ε H t x) (physical ε H t x) v =
      sqrtM v * Γ (quotient ε H t x) (quotient ε H t x) v :=
    (gamma_physical (h.quotient_cont ht x) hb v).symm
  rw [he, ← inv_pow]
  have hd := (h.deriv ht (y,v)).const_mul (sqrtM v)
  rw [source, mul_left_comm] at hd
  exact hd

/-- The scaled perturbation satisfies precisely the equation used in
the comparison energy estimate. -/
theorem Mild.fluctuation_flow (h : Mild ε S B d H) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 S) (y v : Vel) :
    HasDerivWithinAt (fun s => fluctuation ε H s (freeX ε s y v) v)
      (ε⁻¹ * Γ (fluctuation ε H t (freeX ε t y v)) (fluctuation ε H t (freeX ε t y v)) v +
        2 * ε⁻¹ ^ 2 * Γ sqrtM (fluctuation ε H t (freeX ε t y v)) v) (Icc 0 S) t := by
  let x := freeX ε t y v
  let f := fluctuation ε H t x
  have hline : (fun s => fluctuation ε H s (freeX ε s y v) v) =
      fun s => ε⁻¹ * (H s (y,v) - sqrtM v) := by
    funext s
    rw [fluctuation,quotient_line]
  have hq : fibre ε t (H t) (y,v) = (fun u => sqrtM u + ε * f u) :=
    funext (quotient_expand hε H t x)
  obtain ⟨_,hb⟩ := h.fluctuation_bound
  have hd := ((h.deriv ht (y,v)).sub_const (sqrtM v)).const_mul ε⁻¹
  rw [source,hq,gamma_expand ε (h.fluctuation_cont ht x) (hb t ht x)] at hd
  rw [hline]
  convert! hd using 1
  unfold x
  field_simp

end BoltzmannBlowup.Fluid.Regular
