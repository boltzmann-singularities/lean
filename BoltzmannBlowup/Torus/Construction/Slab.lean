module

public import BoltzmannBlowup.Torus.Construction.Core

/-!
# The slab solution as a definite object

`slabSol d` is the pointwise limit of the Picard iterates of the positive map
`eq:map` (2.7) with datum `eq:data` (1.2). For `0 < d ≤ ε₁` it is the fixed
point of `focusing_construction`, with the constants `Cρ₀`, `Cg₀` of the line
weight `W`. All later sections refer to this object.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The density constant of the line weight `W`. -/
def Cρ₀ : ℝ := Classical.choose W_lineWeight

/-- The gain constant of the line weight `W`. -/
def Cg₀ : ℝ := Classical.choose (Classical.choose_spec W_lineWeight)

/-- The density constant is non-negative. -/
theorem Cρ₀_nonneg : 0 ≤ Cρ₀ := (Classical.choose_spec (Classical.choose_spec W_lineWeight)).1

/-- The gain constant is non-negative. -/
theorem Cg₀_nonneg : 0 ≤ Cg₀ := (Classical.choose_spec (Classical.choose_spec W_lineWeight)).2.1

/-- `W` is a line weight with gain majorant `P` and the constants `Cρ₀`, `Cg₀`. -/
theorem W_lineWeight₀ : LineWeight W P Cρ₀ Cg₀ :=
  (Classical.choose_spec (Classical.choose_spec W_lineWeight)).2.2

/-- The amplitude threshold of the slab construction. -/
def ε₁ : ℝ := 1 / (16 * (Cρ₀ + Cg₀ + 1))

/-- The threshold `ε₁` is positive. -/
theorem ε₁_pos : 0 < ε₁ := by
  have := Cρ₀_nonneg; have := Cg₀_nonneg
  unfold ε₁; positivity

/-- The sandwich constant. -/
def Cs : ℝ := max (2 * Cρ₀) (4 * Cg₀)

/-- The sandwich constant is non-negative. -/
theorem Cs_nonneg : 0 ≤ Cs := le_max_of_le_left (by have := Cρ₀_nonneg; positivity)

/-- The Picard iterates of the slab map. -/
def slabIter (d : ℝ) (n : ℕ) : Gas := picard (slabMap (datum d)) n

/-- The slab solution: the pointwise limit of the Picard iterates. -/
def slabSol (d : ℝ) : Gas := fun t x v => limUnder atTop (fun n => slabIter d n t x v)

/-- Below `ε₁` the smallness condition of the positive iteration holds. -/
theorem small_of_le {d : ℝ} (hds : d ≤ ε₁) : 16 * d * (Cρ₀ + Cg₀ + 1) ≤ 1 := by
  have := Cρ₀_nonneg; have := Cg₀_nonneg
  unfold ε₁ at hds
  rw [le_div_iff₀ (by positivity)] at hds
  linarith

/-- The basic properties of the slab solution. -/
theorem slabSol_spec {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    BorelGas (slabSol d) ∧ slabMap (datum d) (slabSol d) = slabSol d ∧
    (∀ t x v, Tendsto (fun n => slabIter d n t x v) atTop (𝓝 (slabSol d t x v))) ∧
    Periodic (slabSol d) ∧
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      0 ≤ slabSol d t x v ∧ slabSol d t x v ≤ 2 * d * W t x v ∧
      Real.exp (-(Cs * d)) * free d t x v ≤ slabSol d t x v ∧
      slabSol d t x v ≤ free d t x v + Cs * d ^ 2 * P v := by
  obtain ⟨f, hb, hfix, hlim, hbd⟩ := exists_slab_solution W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg
    (datum_continuous d) (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd
    (small_of_le hds)
  have hf : slabSol d = f := by
    funext t x v
    exact (hlim t x v).limUnder_eq
  rw [hf]
  have hper := slab_solution_periodic (fun x v k => datum_periodic d x v k) f hfix hlim
  refine ⟨hb, hfix, hlim, hper, fun t ht x v => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hbd t ht x v
  refine ⟨h0, h1, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (datum_pos hd _ _).le) h2
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [mul_comm (2 * d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact le_max_left _ _) hd.le
  · refine h3.trans (add_le_add (le_of_eq rfl) ?_)
    have hP := (P_pos v).le
    have : 4 * d ^ 2 * Cg₀ = 4 * Cg₀ * d ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sq_nonneg d)) hP

/-- The integrated equation on every characteristic of `[0,2]`. -/
theorem slabSol_mildLine {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (z : Vel × Vel) :
    MildLine d 2 (slabSol d) z := by
  obtain ⟨hb, hfix, -, -, hbd⟩ := slabSol_spec hd hds
  obtain ⟨h1, h2, h3, h4⟩ := slab_mild_line W_lineWeight₀ (datum_continuous d)
    (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd hb hfix
    (fun t ht x v => ⟨(hbd t ht x v).1, (hbd t ht x v).2.1⟩) z.1 z.2
  exact ⟨h1, h2, h3, h4⟩

/-- The right side of (1.1) at the origin tends to `-∞` as `t ↑ 1`. -/
theorem slabSol_rhs_atBot {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    Tendsto (fun t => collisionRhs κ (slabSol d) t 0 0) (𝓝[<] 1) atBot := by
  obtain ⟨hb, -, -, -, hbd⟩ := slabSol_spec hd hds
  exact collisionRhs_origin_atBot hd Cs_nonneg hb
    (fun t ht x v => ⟨(hbd t ht x v).1, (hbd t ht x v).2.1, (hbd t ht x v).2.2.1⟩)

end BoltzmannBlowup.Torus
