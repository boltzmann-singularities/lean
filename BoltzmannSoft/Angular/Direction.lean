module

public import BoltzmannSoft.Angular.Law
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The exact law conditional on the cosine

Section 2.1, `eq:shell` (2.2) and `eq:shift` (2.3), also used in the dimension-two
remark. For either sign, the scattering cosine is determined by the length of the
corresponding displacement. Thus the independent randomisation in
`lintegral_angular_average` also works for joint test functions of the
displacement and the cosine. Theorem `lintegral_conditional_direction` gives the
explicit identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft.Isotropy

variable {n : ℕ}
local notation "E" => Space n
local notation "U" => Direction n

/-- A unit-relative-speed shift with either sign a = ±1. -/
def shift (a : ℝ) (e σ : U) : E := (1 / 2 : ℝ) • (e.val + a • σ.val)

private theorem dir_norm (e : U) : ‖e.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using e.property

/-- Squared lengths of the two relative displacements. -/
theorem shift_norm_sq {a : ℝ} (ha : |a| = 1) (e σ : U) :
    ‖shift a e σ‖ ^ 2 = (1 + a * ⟪e.val, σ.val⟫) / 2 := by
  rw [shift, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, ha, dir_norm, dir_norm]
  ring

/-- Exact lengths in §2.1 with the common relative speed factored out. -/
theorem shift_norm {a : ℝ} (ha : |a| = 1) (e σ : U) :
    ‖shift a e σ‖ = Real.sqrt ((1 + a * ⟪e.val, σ.val⟫) / 2) := by
  rw [← shift_norm_sq ha, Real.sqrt_sq (norm_nonneg _)]

private theorem recover_cosine {a : ℝ} (ha : |a| = 1) (e σ : U) :
    a * (2 * ‖shift a e σ‖ ^ 2 - 1) = ⟪e.val, σ.val⟫ := by
  rw [shift_norm_sq ha]
  calc
    _ = a ^ 2 * ⟪e.val, σ.val⟫ := by ring
    _ = _ := by rw [← sq_abs a, ha, one_pow, one_mul]

/-- Conditional on the scattering cosine, either displacement has a
fresh uniform direction and the prescribed length. This joint identity
includes possible zero displacements without normalising such vectors. -/
theorem lintegral_conditional_direction (k : Law n) {a : ℝ} (ha : |a| = 1)
    {F : ℝ × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : U × U, F (⟪z.1.val, z.2.val⟫, shift a z.1 z.2) ∂angularLaw k) =
      ∫⁻ z : U × U, ∫⁻ ω, F (⟪z.1.val, z.2.val⟫,
        Real.sqrt ((1 + a * ⟪z.1.val, z.2.val⟫) / 2) • ω.val)
          ∂k.marginal ∂angularLaw k := by
  let G := fun u : E => F (a * (2 * ‖u‖ ^ 2 - 1), u)
  have hG : Measurable G := hF.comp (by fun_prop)
  have hm : Measurable (Function.uncurry (shift (n := n) a)) := by
    unfold Function.uncurry shift
    fun_prop
  have he (R : E ≃ₗᵢ[ℝ] E) (e σ : U) :
      shift a (rotateDir R e) (rotateDir R σ) = R (shift a e σ) := by
    simp only [shift, rotateDir, map_smul, map_add]
  refine Eq.trans ?_ ((lintegral_angular_average k hG hm he).trans ?_)
  · refine lintegral_congr fun z => ?_
    unfold G
    rw [recover_cosine ha]
  · refine lintegral_congr fun z => lintegral_congr fun ω => ?_
    unfold G
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), dir_norm, mul_one,
      recover_cosine ha, shift_norm ha]

end BoltzmannSoft.Isotropy
