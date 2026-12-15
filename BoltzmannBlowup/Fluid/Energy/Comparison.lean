module

public import BoltzmannBlowup.Fluid.Energy.Bootstrap

/-!
# Comparison of the exact and approximate fluctuations

This is the a priori energy estimate for §2, `sec:regular` and
`eq:approx`. Theorem `comparison` bounds the velocity L² error uniformly
in space and in the endpoint of the existence interval. The same
constant controls the full fluctuation for the continuation argument.
It depends only on the final time and the energy bound for the main
comparison profile.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

/-- A constant simultaneously controlling the full phase energy and
the two uniform velocity bounds. -/
def comparisonConstant (T U : ℝ) : ℝ :=
  max (max (energyConstant T U) (embedding * energyConstant T U))
    (1 + 2 * (embedding * (count * U)))

private theorem restore {A B : ℝ} {g a : Vel → ℝ}
    (he : SquareBound volume (fun v => g v - a v) A) (ha : SquareBound volume a B) :
    (∫ v, g v ^ 2) ≤ 2 * (A + B) := by
  simpa only [sub_add_cancel] using (he.add ha).le

/-- The phase-space comparison followed by the uniform velocity estimate. -/
theorem comparison_explicit (T U : ℝ) (hU : 0 ≤ U) :
    Comparison T U (comparisonConstant T U) := by
  intro ε S V W D g A hε hS hST hV hW hD hg hA hi hs t ht x
  have hE := differentiated_error hε hg hA
  obtain ⟨B, he⟩ := hE.regular
  have hbase : energy ((g - A) 0) ≤ count * D := energy_le_of_jets hi
  have hZ : 0 ≤ D + defect ε V W := add_nonneg hD (defect_nonneg ε hV hW)
  have hk : energyConstant T U ≤ comparisonConstant T U :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hemb : embedding * energyConstant T U ≤ comparisonConstant T U :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hc : 1 + 2 * (embedding * (count * U)) ≤ comparisonConstant T U := le_max_right _ _
  rw [add_assoc D] at hs ⊢
  have hsmall : energyConstant T U * (D + defect ε V W) < 1 :=
    ((mul_le_mul_of_nonneg_right hk hZ).trans hs).trans_lt (by norm_num)
  have hen := hE.energy_estimate hε hS hST hU hV hW hD hbase hsmall t ht
  have hjet : embedding * energy ((g - A) t) ≤ comparisonConstant T U * (D + defect ε V W) := by
    refine (mul_le_mul_of_nonneg_left hen embedding_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hemb hZ
  refine ⟨((he.regularSlice ht).value x).trans hjet, ?_⟩
  have h₀ : ([] : List (Fin 3)).length ≤ 3 := by simp
  have hfull := restore (g := g t x) (a := A t x)
    ((he.uniform_slice h₀ ht x).widen (hjet.trans hs))
    ((hA.1.uniform_slice h₀ ht x).widen
      (mul_le_mul_of_nonneg_left (hA.1.energy_le ht) embedding_pos.le))
  exact hfull.trans ((le_of_eq (by ring)).trans hc)

/-- Uniform comparison for every closed existence interval contained in
`[0,T]`. In particular, the constant does not depend on the residual bounds. -/
theorem comparison (T U : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    ∃ C, 0 < C ∧ Comparison T U C := by
  have h : energyConstant T U ≤ comparisonConstant T U :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact ⟨comparisonConstant T U,
    (zero_lt_one.trans_le one_le_count).trans_le ((count_le_energyConstant hT hU).trans h),
    comparison_explicit T U hU⟩

end BoltzmannBlowup.Fluid.Energy
