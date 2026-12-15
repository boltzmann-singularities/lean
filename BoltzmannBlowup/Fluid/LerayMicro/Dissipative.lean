module

public import BoltzmannBlowup.Fluid.LerayMicro.SourceExpansion

/-!
# The small coefficient in front of the collision production

The velocity cutoff in Remark 4 (`sec:conclude`) truncates the
quadratic collision invariants so slowly that the term with one
factor ε in front of the squared collision rate remains small.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- Uniform coefficient for the square of the collision rate. -/
def coefficient (ε : ℝ) := ε + 4 * Real.sqrt ε

variable {W : Vel → ℝ} {ε : ℝ} {F : Gas} {z : ST}

/-- Momentum and energy are polynomially bounded by the squared
velocity bracket. -/
theorem mode_bound (hw : W = energy ∨ ∃ j, W = coord j) (v : Vel) :
    |W v| ≤ 1 + ‖v‖^2 := by
  rcases hw with rfl | ⟨j,rfl⟩
  · rw [energy,abs_of_nonneg (by positivity)]
    linarith only [sq_nonneg ‖v‖]
  · exact (show |v j| ≤ ‖v‖ from PiLp.norm_apply_le v j).trans (by
      linarith only [sq_nonneg (‖v‖ - 1),norm_nonneg v])

/-- The projection identities apply to both moment tests. -/
theorem mode (hw : W = energy ∨ ∃ j, W = coord j) : Spectral.CollisionMode W := by
  rcases hw with rfl | ⟨j,rfl⟩
  · exact Spectral.CollisionMode.pressure
  · exact Spectral.CollisionMode.coord j

/-- Uniform bound valid at every positive value of the scaling parameter. -/
theorem cut_bound (hε : 0 < ε) (hw : W = energy ∨ ∃ j, W = coord j) (v : Vel) :
    ε * |W v * cutoff ε v| ≤ coefficient ε := by
  by_cases hc : cutoff ε v = 0
  · rw [hc,mul_zero,abs_zero,mul_zero,coefficient]
    positivity
  have ht := pow_le_pow_left₀ (mul_nonneg (scale_pos hε).le (norm_nonneg v))
    (cutoff_support hc) 2
  rw [mul_pow,scale_sq hε.le] at ht
  have hb := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg ε)
  rw [← mul_assoc,Real.mul_self_sqrt hε.le] at hb
  rw [abs_mul,abs_of_nonneg (cutoff_nonneg _ _),← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (cutoff_le _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mode_bound hw v) hε.le).trans ?_
  rw [coefficient]
  linarith only [hb]

/-- Source terms at a single collision are dominated by the scaled
production in the quadratic part. -/
theorem dissipative_le (hε : 0 < ε) (hw : W = energy ∨ ∃ j, W = coord j)
    {p : LerayEntropy.Pair} (hp : 0 ≤ F z.1 z.2 p.1) :
    |dissipative W ε F z p| ≤ coefficient ε * rate ε F z.1 z.2 p ^ 2 := by
  have hg := gamma_bounds (div_nonneg hp (M_pos p.1).le)
  rw [dissipative,abs_mul,abs_of_nonneg (sq_nonneg (rate ε F z.1 z.2 p)),abs_mul,abs_mul,abs_of_pos hε,
    abs_of_nonneg hg.1]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le hg.2)
    (abs_nonneg _)).trans (cut_bound hε hw p.1)

/-- The quadratic term is integrable in collision space with a
small coefficient in its integral bound. -/
theorem dissipative_bound (h : Leading.Fiber ε F z.1 z.2)
    (hw : W = energy ∨ ∃ j, W = coord j) :
    Integrable (dissipative W ε F z) collisionVolume ∧
    |∫ p, dissipative W ε F z p ∂collisionVolume| ≤ coefficient ε * production ε F z := by
  have ht : Measurable gamma := by unfold gamma; fun_prop
  have hm : Measurable (fun p : LerayEntropy.Pair =>
      ε * gamma (F z.1 z.2 p.1 / M p.1) * (W p.1 * cutoff ε p.1)) :=
    (((ht.comp (h.meas.div continuous_M.measurable)).const_mul ε).mul
      ((mode hw).growth.1.continuous.measurable.mul
        (cutoff_smooth ε).continuous.measurable)).comp measurable_fst
  have hj := h.collision.integrable_sq.const_mul (coefficient ε)
  have hn : ∀ᵐ p ∂collisionVolume, 0 ≤ F z.1 z.2 p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h.nonneg
  have hl : ∀ᵐ p ∂collisionVolume, ‖dissipative W ε F z p‖ ≤
      coefficient ε * rate ε F z.1 z.2 p ^ 2 := by
    filter_upwards [hn] with p hp
    rw [Real.norm_eq_abs]
    exact dissipative_le h.pos hw hp
  have hi : Integrable (dissipative W ε F z) collisionVolume :=
    hj.mono' (hm.aestronglyMeasurable.mul h.collision.integrable_sq.aestronglyMeasurable) hl
  refine ⟨hi,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm hj hl).trans_eq (integral_const_mul ..))

/-- Young's inequality with a free coefficient for the squared rate. -/
theorem error_integral {a B : ℝ} (ha : 0 < a) (h : Leading.Fiber ε F z.1 z.2)
    (he : SquareBound collisionVolume (error W ε F z) B) :
    |2 * ∫ p, rate ε F z.1 z.2 p * error W ε F z p ∂collisionVolume| ≤
      a * production ε F z + a⁻¹ * B := by
  have hi := h.collision.integrable_mul he.memLp
  have hj := h.collision.integrable_sq.const_mul a
  have hk := he.int.const_mul a⁻¹
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hi.const_mul 2).norm (hj.add hk) ?_).trans ?_)
  · intro p
    simp only [Real.norm_eq_abs,Pi.add_apply,Pi.mul_apply]
    let r := rate ε F z.1 z.2 p
    let b := error W ε F z p
    change |2*(r*b)| ≤ a*r^2 + a⁻¹*b^2
    rw [abs_le]
    constructor
    · field_simp
      linarith only [sq_nonneg (a*r+b)]
    · field_simp
      linarith only [sq_nonneg (a*r-b)]
  · rw [integral_add' hj hk,integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he.le (by positivity))

end BoltzmannBlowup.Fluid.LerayMicro.Source
