module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale

/-!
# Angular integration of the algebraic transverse tail

In §3.3 after (3.4), `eq:pulse`, a velocity shell of radius $K$
sees a transverse weight with mean bounded by a multiple of
$\langle y\rangle^{-2}$. The bound `angular` follows by dividing
the transverse distances into dyadic ranges and integrating over
cylinders. It applies to scalar and vector moments alike.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

private def tube (K : ℝ) (y : Vel) (i : ℕ) : Set Vel :=
  {z | ‖z‖ ≤ 4*K ∧ ‖transverse y z‖ ≤ 12*K*2^i / bracket y}

private def part (A K : ℝ) (y : Vel) (i : ℕ) (z : Vel) : ℝ :=
  (tube K y i).indicator (fun _ => A * (((2:ℝ)^i)^4)⁻¹) z

private theorem part_integrable (A K : ℝ) (y : Vel) (i : ℕ) :
    Integrable (part A K y i) := by
  have hc : Continuous (transverse y) := by
    unfold transverse
    exact continuous_id.sub
      (((continuous_id.inner (𝕜 := ℝ) continuous_const).div_const _).smul continuous_const)
  have hm : MeasurableSet (tube K y i) :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le hc.norm.measurable measurable_const)
  have hf : volume (tube K y i) < ⊤ :=
    lt_of_le_of_lt (measure_mono (show tube K y i ⊆ Metric.closedBall 0 (4*K) from
      fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.1))
        (measure_closedBall_lt_top ..)
  exact (integrable_indicator_iff hm).mpr (integrableOn_const
    (C := A * (((2:ℝ)^i)^4)⁻¹) hf.ne)

private theorem part_estimate {A K : ℝ} (ha : 0 ≤ A) (hk : 0 < K) (y : Vel) (i : ℕ) :
    (∫ z, part A K y i z) ≤
      (9216 * Real.pi * A * K^3 * bracket y^(-2:ℝ)) * ((1:ℝ)/4)^i := by
  have hb := bracket_pos y
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (integral_tube (f := part A K y i) (A := 4*K) (B := 12*K*2^i / bracket y)
    (C := A * (((2:ℝ)^i)^4)⁻¹) (by positivity) (by positivity) y ?_ ?_).trans_eq ?_
  · intro z
    unfold part
    by_cases h : z ∈ tube K y i
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [indicator_of_notMem h, norm_zero]
      positivity
  · intro z hz
    by_contra h
    exact hz (indicator_of_notMem (show z ∉ tube K y i from h) _)

  · rw [Real.rpow_neg hb.le, Real.rpow_ofNat, div_pow ((1:ℝ)) 4, one_pow,
      show (4:ℝ) = 2^2 by norm_num, pow_right_comm (2:ℝ) 2 i]
    field_simp
    ring

private theorem part_nonneg {A : ℝ} (ha : 0 ≤ A) (K : ℝ) (y z : Vel) (i : ℕ) :
    0 ≤ part A K y i z := by
  exact indicator_nonneg (fun _ _ => by positivity) _

private theorem part_bound {A K : ℝ} (ha : 0 ≤ A) (hk : 0 < K) (y z : Vel)
    (hz : ‖z‖ ≤ 4*K) {N : ℕ} (hN : 1+‖y‖ < (2:ℝ)^N) :
    A * ((1 + ‖transverse z y‖^2)^6)⁻¹ ≤ ∑ i ∈ Finset.range N, part A K y i z := by
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near (one_le_bracket (transverse z y))
    (by norm_num : (1:ℝ) < 2)
  have hiN : i < N := by
    by_contra! hle
    exact ((hN.trans_le (pow_le_pow_right₀ (by norm_num) hle)).not_ge)
      (hi.trans ((bracket_le _).trans (by linarith [transverse_le z y])))
  have hb : z ∈ tube K y i := by
    refine ⟨hz, (le_div_iff₀ (bracket_pos y)).mpr ?_⟩
    rw [mul_comm]
    have h₁ := mul_le_mul_of_nonneg_right (bracket_le y) (norm_nonneg (transverse y z))
    rw [add_mul, one_mul, ← area_swap] at h₁
    rw [pow_succ] at hj
    have h₂ := (norm_le_bracket (transverse z y)).trans hj.le
    have h₃ := mul_le_mul hz h₂ (norm_nonneg _) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)) hk.le
    linarith [transverse_le y z]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => part A K y k z)
    (fun k _ => part_nonneg ha _ _ _ _) (Finset.mem_range.mpr hiN))
  rw [part, indicator_of_mem hb]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← one_div, ← one_div (((2:ℝ)^i)^4)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hsq := pow_le_pow_left₀ (by positivity) hi 2
  rw [bracket, Real.sq_sqrt (by positivity)] at hsq
  rw [show 4 = 2*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hsq 2).trans
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖transverse z y‖]) (by decide))


private theorem quarters (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1:ℝ)/4)^i ≤ 2 := by
  have he := geom_sum_mul ((1:ℝ)/4) N
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) N]

/-- Uniform angular estimate at every velocity scale, including for
vector-valued integrands. The constant is independent of the scale. -/
theorem angular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C > (0 : ℝ), ∀ {f : Vel → E} {A K : ℝ} {y : Vel}, 0 ≤ A → 0 < K →
      (∀ z, f z ≠ 0 → K/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4*K ∧
        ‖f z‖ ≤ A * ((1 + ‖transverse z y‖^2)^6)⁻¹) →
      ‖∫ z, f z‖ ≤ C * A * K^3 * bracket y^(-2:ℝ) := by
  refine ⟨18432 * Real.pi, by positivity, fun {f A K y} ha hk hf => ?_⟩
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1+‖y‖) (by norm_num : (1:ℝ) < 2)
  have hm (z : Vel) : ‖f z‖ ≤ ∑ i ∈ Finset.range N, part A K y i z := by
    by_cases h : f z = 0
    · rw [h, norm_zero]
      exact Finset.sum_nonneg fun k _ => part_nonneg ha _ _ _ _
    obtain ⟨_, hz, hu⟩ := hf z h
    exact hu.trans (part_bound ha hk y z hz hN)
  have hi (i : ℕ) (_ : i ∈ Finset.range N) := part_integrable A K y i
  refine (norm_integral_le_of_norm_le (integrable_finsetSum _ hi)
    (Eventually.of_forall hm)).trans ?_
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum (fun i _ => part_estimate ha hk y i)).trans ?_
  rw [← Finset.mul_sum]
  have hb := bracket_pos y
  exact (mul_le_mul_of_nonneg_left (quarters N) (by positivity)).trans_eq (by ring)

end BoltzmannBlowup.Fluid.GaussianPulse
