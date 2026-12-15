module

public import BoltzmannBlowup.Fluid.Current.Defect
public import BoltzmannBlowup.Fluid.Gain.Weights

/-!
# Squared phase norm of the attenuated error profile

For `eq:match` in §6 we use Cauchy–Schwarz in velocity with weight
\(V^{-13/4}\). This leaves the weight \(V^{21/4}\) on the square
of the narrow profile. Integration in space gains three further
powers of its inverse width. The remaining exponent
\(2(q+b)+3b-21/4\) is strictly larger than three.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Gain

/-- The weighted square used on phase space in the current estimate. -/
def square (f : Vel → Vel → ℝ) (z : Phase) : ℝ :=
  bracket z.2 ^ ((21 : ℝ) / 4) * f z.1 z.2 ^ 2

/-- Measurability of the weighted phase square. -/
theorem square_measurable {f : Vel → Vel → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (square f) :=
  (show Measurable (fun z : Phase => bracket z.2 ^ ((21 : ℝ) / 4)) by
    unfold bracket; fun_prop).mul (hf.pow_const 2)

/-- Nonnegativity of the phase square. -/
theorem square_nonneg (f : Vel → Vel → ℝ) (z : Phase) : 0 ≤ square f z :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)

private def exponent : ℝ := 2 * order + 3 * transportB - 21 / 4

private theorem exponent_gt : 3 < exponent := by
  norm_num [exponent, order, decayQ, transportB]

private theorem packet_formula (ε T t : ℝ) (x v : Vel) :
    square (narrow ε T order t) (x,v) =
      bracket v ^ ((21 : ℝ) / 4 - 2 * order) *
        bracket ((bracket v ^ transportB) • (((T - t) / ε) • v) +
          (bracket v ^ transportB) • x) ^ (-(16 : ℝ)) := by
  have hv := bracket_pos v
  simp only [square, narrow, Y, freeX, smul_add, mul_pow]
  rw [← mul_assoc, ← Real.rpow_mul_natCast hv.le, ← Real.rpow_add hv,
    ← Real.rpow_mul_natCast (bracket_pos _).le, add_comm
      ((bracket v ^ transportB) • x)]
  norm_num [sub_eq_add_neg, mul_comm order]

private theorem scale_power (v : Vel) (D : ℝ) :
    bracket v ^ ((21 : ℝ) / 4 - 2 * order) *
      (|(bracket v ^ transportB)|⁻¹ ^ Module.finrank ℝ Vel * D) =
      D * bracket v ^ (-exponent) := by
  have hv := bracket_pos v
  rw [show Module.finrank ℝ Vel = 3 by simp [Vel],
    abs_of_pos (by positivity : 0 < bracket v ^ transportB),
    ← Real.rpow_neg hv.le, ← Real.rpow_mul_natCast hv.le, ← mul_assoc,
    ← Real.rpow_add hv, mul_comm D]
  congr 2
  unfold exponent
  push_cast
  ring

/-- Spatial integration of the weighted square pays exactly the volume
of the dilated profile. -/
private theorem packet_space :
    ∃ D > (0 : ℝ), ∀ ε T t v,
      IntegralBound volume (fun x => square (narrow ε T order t) (x,v))
        (D * bracket v ^ (-exponent)) := by
  obtain ⟨D, hD, hd⟩ := polynomial_mass (show 3 < (16 : ℝ) by norm_num)
  refine ⟨D, hD, fun ε T t v => ?_⟩
  have h := hd.affine ((bracket v ^ transportB) • (((T - t) / ε) • v))
    (r := bracket v ^ transportB) (Real.rpow_pos_of_pos (bracket_pos _) _).ne'
  simp_rw [packet_formula]
  rw [← scale_power]
  exact h.const_mul (Real.rpow_nonneg (bracket_pos _).le _)

/-- Uniform weighted phase estimate for every translated narrow error profile. -/
theorem packet_square :
    ∃ D > (0 : ℝ), ∀ ε T t,
      IntegralBound (volume.prod volume) (square (narrow ε T order t)) D := by
  obtain ⟨A, hA, ha⟩ := packet_space
  obtain ⟨B, hB, hb⟩ := polynomial_mass exponent_gt
  refine ⟨A * B, by positivity, fun ε T t => ⟨by positivity, ?_⟩⟩
  have hn : Measurable (Function.uncurry (narrow ε T order t)) :=
    ((continuous_narrow ε T order).comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable (fun z => ENNReal.ofReal |square (narrow ε T order t) z|) :=
    (square_measurable hn).norm.ennreal_ofReal
  rw [lintegral_prod_symm' _ hm]
  refine (lintegral_mono (fun v => (ha ε T t v).le)).trans ?_
  exact (lintegral_mono (fun v => ENNReal.ofReal_le_ofReal (le_abs_self
    (A * bracket v ^ (-exponent))))).trans (hb.const_mul hA.le).le

end BoltzmannBlowup.Fluid.Current
