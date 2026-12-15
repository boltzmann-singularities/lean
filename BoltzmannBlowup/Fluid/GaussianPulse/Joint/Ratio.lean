module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Scalar
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Transverse

/-!
# Normalising an inverse bracket along a motion

The transverse and axial factors in `eq:pulse` both have exponent
$-24$. Their moving denominators are divided by the base value and
multiplied by a power of the moving direction length. The resulting
polynomial ratio is one at the identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

/-- Reciprocal of the one-dimensional bracket. -/
def unitScale (x : ℝ) : ℝ := (Real.sqrt (1+x^2))⁻¹

/-- The reciprocal bracket is positive. -/
theorem unitScale_pos (x : ℝ) : 0 < unitScale x := by unfold unitScale; positivity

/-- The reciprocal bracket is at most one. -/
theorem unitScale_le (x : ℝ) : unitScale x ≤ 1 := by
  exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by simp [sq_nonneg]))

/-- Squaring the reciprocal bracket. -/
theorem unitScale_sq (x : ℝ) : unitScale x ^ 2 = (1+x^2)⁻¹ := by
  rw [unitScale, inv_pow, Real.sq_sqrt (by positivity)]

/-- Multiplication by the argument remains bounded. -/
theorem unitScale_mul (x : ℝ) : unitScale x * |x| ≤ 1 := by
  rw [unitScale, inv_mul_le_iff₀ (by positivity), mul_one]
  exact Real.le_sqrt_of_sq_le (by simp)

/-- Elementary normalisation identity for both angular denominators. -/
theorem normalized (x c z : ℝ) :
    (unitScale x)^2 * c^2 + (unitScale x * (c*z))^2 = c^2 * (1+z^2) / (1+x^2) := by
  rw [mul_pow, unitScale_sq, mul_pow, div_eq_mul_inv]
  ring

variable {M : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pass from a compact model for the normalised denominator to the
actual inverse bracket. Its ratio only needs to hold as a germ. -/
theorem weight_bound {b c : E × Param → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n p, ∀ e : E, ‖e‖ ≤ 4 →
      ∀ f : Phase → ℝ, c (e,0) = 1 →
      (∀ q, b (e,parameter ε (cost n p) a q) =
        c (e,parameter ε (cost n p) a q) * (1+(f q)^2) / (1+(f 0)^2)) →
      Jets.Bound m (fun q => ((1+(f q)^2)^12)⁻¹)
        (C * loss m n p * ((1+(f 0)^2)^12)⁻¹) := by
  let G := fun x => c x ^ 12 * Jets.inverse12 (b x)
  have hG : ContDiff ℝ ∞ G := (hc.pow 12).mul (Jets.inverse12_smooth.comp hb)
  obtain ⟨C,hC,h⟩ := model_bound hG ε m hM
  refine ⟨C,hC,fun {a} ha n p e he f h₀ hf => ?_⟩
  let r := fun q => (e,parameter ε (cost n p) a q)
  have hr : Continuous r := continuous_const.prodMk (parameter_smooth _ _ _).continuous
  have hc₀ : c (r 0) = 1 := by rw [show r 0 = (e,0) by simp [r,parameter_zero],h₀]
  have hb₀ : (b ∘ r) 0 = 1 := by
    change b (e,parameter ε (cost n p) a 0) = 1
    rw [hf, parameter_zero, h₀, one_mul, div_self (by positivity)]
  refine h ha (one_le_cost n p) e he (by positivity) ?_
  filter_upwards [Jets.inverse12_eventually (hb.continuous.comp hr) hb₀,
    ((hc.continuous.comp hr).tendsto 0).eventually (lt_mem_nhds
      (show 0 < (c ∘ r) 0 by rw [Function.comp_apply,hc₀]; norm_num))] with q hi hq
  exact Jets.factor_identity (by positivity) (by positivity) hq (hf q) hi

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
