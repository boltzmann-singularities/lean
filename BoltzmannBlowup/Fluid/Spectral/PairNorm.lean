module

public import BoltzmannBlowup.Fluid.Spectral.CollisionMode
public import BoltzmannBlowup.Fluid.LerayEntropy.Weak

/-!
# Velocity and collision pair estimates in L²

For the flux expansion of Remark 4 after `sec:conclude`,
`pair_le` is Cauchy–Schwarz for representatives. The weighted
projection estimate `projection_le` allows polynomial weights in
this pairing.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy (pairing norm_square)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}

/-- Unweighted L² norm of a real representative. -/
def size (μ : Measure X) (u : X → ℝ) : ℝ := Real.sqrt (∫ x, u x ^ 2 ∂μ)

/-- Nonnegativity of the L² norm. -/
theorem size_nonneg (μ : Measure X) (u : X → ℝ) : 0 ≤ size μ u := Real.sqrt_nonneg _

/-- The square of the L² norm is the integral of the square. -/
theorem size_sq (μ : Measure X) (u : X → ℝ) : size μ u ^ 2 = ∫ x, u x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Cauchy–Schwarz for representatives. -/
theorem pair_le (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ size μ u * size μ v := by
  rw [← pairing hu hv,size,size,← norm_square hu,← norm_square hv,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- Domination by a constant multiple preserves L² and bounds the norm. -/
theorem size_mono {B : ℝ} (hB : 0 ≤ B) (hu : MemLp u 2 μ)
    (hv : AEStronglyMeasurable v μ) (h : ∀ᵐ x ∂μ, |v x| ≤ B * |u x|) :
    MemLp v 2 μ ∧ size μ v ≤ B * size μ u := by
  have hm : MemLp v 2 μ := by
    apply (hu.const_mul B).mono hv
    filter_upwards [h] with x hx
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hB] using hx
  refine ⟨hm,le_of_sq_le_sq ?_ (mul_nonneg hB (size_nonneg ..))⟩
  rw [size_sq,mul_pow,size_sq,← integral_const_mul]
  refine integral_mono_ae hm.integrable_sq (hu.integrable_sq.const_mul _) ?_
  filter_upwards [h] with x hx
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

variable {W H : Vel → ℝ}

/-- Any temperate multiplier can be inserted on the projected variable. -/
theorem projection_mem (hw : Function.HasTemperateGrowth W) (H : Vel → ℝ) :
    MemLp (fun v => W v * P H v) 2 volume := by
  convert Expansion.memLp_sqrtM_mul (hw.mul (CollisionMode.projected H).growth) using 1
  ext v
  simp only [Pi.mul_apply,mul_left_comm (sqrtM v),sqrtM_relative]

/-- Square-integrability of the weighted five-mode profile. -/
theorem profile_integrable (hw : Function.HasTemperateGrowth W) :
    Integrable (fun v => W v ^ 2 * ∑ i : Fin 5, basis i v ^ 2) := by
  simp only [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have hi := (Expansion.memLp_sqrtM_mul (hw.mul (CollisionMode.basic i).growth)).integrable_sq
  refine hi.congr (ae_of_all _ fun v => ?_)
  simp only [basis_eq,Pi.mul_apply]
  ring

/-- Fixed constant controlling the weighted projection. -/
def profileNorm (W : Vel → ℝ) :=
  Real.sqrt (∫ v, W v ^ 2 * ∑ i : Fin 5, basis i v ^ 2)

/-- Weighted L² control of the projected fluctuation. -/
theorem projection_le (hw : Function.HasTemperateGrowth W) (hh : MemLp H 2 volume) :
    size volume (fun v => W v * P H v) ≤ profileNorm W * size volume H := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg ..))
  have hn (v) : 0 ≤ W v ^ 2 * ∑ i : Fin 5, basis i v ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [size_sq,mul_pow,profileNorm,Real.sq_sqrt (integral_nonneg hn),size_sq,
    ← integral_mul_const]
  refine integral_mono (projection_mem hw H).integrable_sq ((profile_integrable hw).mul_const _)
    fun v => ?_
  rw [mul_pow,mul_assoc,mul_comm (∑ i, basis i v ^ 2)]
  exact mul_le_mul_of_nonneg_left (P_pointwise hh v) (sq_nonneg _)

end BoltzmannBlowup.Fluid.Spectral
