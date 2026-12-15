module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Fourth

/-!
# Products of two spatial H² coefficients

In §2 (`sec:regular`, `eq:approx`) every term in the product rule for
the kinetic collision integral has at most two spatial derivatives
between its factors. `scalar_product` estimates each such term for
two compactly supported spatial profiles, ready for velocity integration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {u w : Vel → ℝ} {l m : List Idx}

/-- A single positive constant for all spatial product estimates. -/
def scalarConstant := 1 + pointConstant + sixConstant ^ 3

/-- Positivity of the constant in the scalar product estimate. -/
theorem scalarConstant_pos : 0 < scalarConstant := by
  have := six_nonneg
  unfold scalarConstant pointConstant
  positivity

/-- Derivative products are square-integrable on compact tests. -/
theorem scalar_integrable (hu : Test u) (hw : Test w) (l m : List Idx) :
    Integrable (fun x => xDeriv l u x ^ 2 * xDeriv m w x ^ 2) := by
  simp only [← mul_pow]
  exact (test_mem (test_mul (test_jet hu l) (test_jet hw m))).integrable_sq

private theorem zeroth (hu : Test u) (hw : Test w) (hm : m.length ≤ 2) :
    (∫ x, u x ^ 2 * xDeriv m w x ^ 2) ≤ scalarConstant * scalarSq u * scalarSq w := by
  let B := scalarConstant * scalarSq u
  have hb : 0 ≤ B := mul_nonneg scalarConstant_pos.le (scalarSq_nonneg u)
  have hle : pointConstant ≤ scalarConstant := by
    unfold scalarConstant
    linarith only [pow_nonneg six_nonneg 3]
  have hi := (test_mem (test_jet hw m)).integrable_sq
  refine (integral_mono (scalar_integrable hu hw [] m) (hi.const_mul B) (fun x => ?_)).trans ?_
  · exact mul_le_mul_of_nonneg_right ((pointwise hu x).trans
      (mul_le_mul_of_nonneg_right hle (scalarSq_nonneg u))) (sq_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (scalar_jet_le w hm) hb

private theorem squared_first (hu : Test u) (hl : l.length ≤ 1) :
    SquareBound volume (fun x => xDeriv l u x ^ 2) (sixConstant ^ 3 * scalarSq u ^ 2) := by
  have hj := test_jet hu l
  have hm : MemLp (fun x => xDeriv l u x ^ 2) 2 volume := by
    simpa only [sq] using test_mem (test_mul hj hj)
  refine ⟨(hj.smooth.continuous.pow 2).measurable,hm.integrable_sq,?_⟩
  simp only [← pow_mul,Nat.reduceMul]
  exact fourth hj (scalar_jet_le u (hl.trans (by decide)))
    (fun i => scalar_jet_le u (l := i :: l) (by simp [hl]))

private theorem mixed (hu : Test u) (hw : Test w) (hl : l.length ≤ 1) (hm : m.length ≤ 1) :
    (∫ x, xDeriv l u x ^ 2 * xDeriv m w x ^ 2) ≤ scalarConstant * scalarSq u * scalarSq w := by
  have hf := squared_first hu hl
  have hg := squared_first hw hm
  have hh := (le_abs_self _).trans (Spectral.pair_le hf.memLp hg.memLp)
  have hu' := scalarSq_nonneg u
  have hw' := scalarSq_nonneg w
  have hs := six_nonneg
  have hp : 0 ≤ pointConstant := sq_nonneg _
  refine hh.trans ?_
  rw [Spectral.size,Spectral.size,← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  refine (Real.sqrt_le_sqrt (mul_le_mul hf.le hg.le
    (integral_nonneg fun _ => sq_nonneg _) hf.nonneg)).trans ?_
  rw [show sixConstant ^ 3 * scalarSq u ^ 2 * (sixConstant ^ 3 * scalarSq w ^ 2) =
    (sixConstant ^ 3 * scalarSq u * scalarSq w) ^ 2 by ring,Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold scalarConstant; linarith only [hp]) hu') hw'

/-- An H² product bound with any distribution of up to two derivatives. -/
theorem scalar_product (hu : Test u) (hw : Test w) (hl : l.length + m.length ≤ 2) :
    (∫ x, xDeriv l u x ^ 2 * xDeriv m w x ^ 2) ≤ scalarConstant * scalarSq u * scalarSq w := by
  by_cases h₁ : l = []
  · subst l
    exact zeroth hu hw (by simpa using hl)
  by_cases h₂ : m = []
  · subst m
    simp only [xDeriv, mul_comm _ (w _ ^ 2),mul_right_comm scalarConstant (scalarSq u)]
    exact zeroth hw hu (by simpa using hl)
  exact mixed hu hw (by have := List.length_pos_iff.mpr h₂; omega)
    (by have := List.length_pos_iff.mpr h₁; omega)

end BoltzmannBlowup.Fluid.H2
