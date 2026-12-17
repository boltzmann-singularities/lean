module

public import BoltzmannSoft.Plane.Data.Analytic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Finiteness
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrable borderline tails of the datum

For (1.2), use dyadic shells in the Japanese bracket, starting
at radius one. Their volumes grow quadratically and the remaining logarithmic
weight is summable.

§1.2, `eq:datum` (1.2). Main declarations `integrable_critical_log`, `energy_weight_eq` and
`energy_weight_integrable`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter

namespace BoltzmannSoft.Plane

private theorem bracket_ge_one (v : Vel) : 1 ≤ bracket v := by
  unfold bracket
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v‖])

private theorem log_bracket_pos (v : Vel) : 0 < Real.log (Real.exp 1 + bracket v) :=
  Real.log_pos (by linarith only [bracket_ge_one v, Real.exp_pos 1])

/-- The dyadic shell where the velocity bracket lies in [2ⁿ, 2ⁿ⁺¹). -/
private def bracketShell (n : ℕ) : Set Vel :=
  {v | (2 : ℝ) ^ n ≤ bracket v ∧ bracket v < (2 : ℝ) ^ (n+1)}

private theorem bracketShell_measurable (n : ℕ) : MeasurableSet (bracketShell n) := by
  have hm : Measurable bracket := by unfold bracket; fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

private theorem bracketShell_volume (n : ℕ) :
    volume (bracketShell n) ≠ ⊤ ∧
    volume.real (bracketShell n) ≤ ((2 : ℝ) ^ n) ^ 2 * (4 * Real.pi) := by
  have hs : bracketShell n ⊆ ball (0 : Vel) ((2 : ℝ) ^ (n+1)) := by
    intro v hv
    rw [mem_ball, dist_zero_right]
    have h : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (by linarith)
    exact h.trans_lt hv.2
  have hf : volume (ball (0 : Vel) ((2 : ℝ) ^ (n+1))) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    finiteness
  refine ⟨((measure_mono hs).trans_lt hf.lt_top).ne, (measureReal_mono hs hf).trans ?_⟩
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi by positivity), pow_succ (2 : ℝ) n]
  exact le_of_eq (by ring)

private theorem shell_log_lower {n : ℕ} {v : Vel} (h : v ∈ bracketShell n) :
    ((n : ℝ) + 1) * (Real.log 2 / 2) ≤ Real.log (Real.exp 1 + bracket v) := by
  have hn := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n)
    (h.1.trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
  rw [Real.log_pow] at hn
  have h1 := Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right (zero_le_one.trans (bracket_ge_one v)))
  rw [Real.log_exp] at h1
  linarith only [hn, h1, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The exact radial integrability test for the energy in the dimension-two remark. -/
theorem integrable_critical_log {p : ℝ} (hp : 1 < p) :
    Integrable (fun v : Vel =>
      (bracket v ^ 2 * Real.log (Real.exp 1 + bracket v) ^ p)⁻¹) := by
  let f := fun v : Vel => (bracket v ^ 2 * Real.log (Real.exp 1 + bracket v) ^ p)⁻¹
  let c := Real.log 2 / 2
  let K := 4 * Real.pi / c ^ p
  let B := fun n : ℕ => (((2 : ℝ) ^ n) ^ 2 * (((n : ℝ) + 1) * c) ^ p)⁻¹
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hm : Measurable f := by unfold f bracket; fun_prop
  have hb (n : ℕ) (v : Vel) (hv : v ∈ bracketShell n) : ‖f v‖ ≤ B n := by
    have hL := log_bracket_pos v
    have hV : 0 < bracket v := zero_lt_one.trans_le (bracket_ge_one v)
    unfold f B
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (by positivity) hv.1 2)
      (Real.rpow_le_rpow (by positivity) (shell_log_lower hv) (zero_le_one.trans hp.le))
      (by positivity) (by positivity))
  have hi (n : ℕ) : IntegrableOn (fun _ : Vel => B n) (bracketShell n) :=
    integrableOn_const (bracketShell_volume n).1
  have hu : (⋃ n : ℕ, bracketShell n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (bracket_ge_one v) (by norm_num : (1 : ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨n, hlo, hhi⟩
  change Integrable f
  rw [← integrableOn_univ, ← hu]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro n
    refine (hi n).integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (bracketShell_measurable n)] with v hv using hb n v hv
  · have hs := (Real.summable_one_div_nat_add_rpow 1 p).mpr hp
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) ?_
      (hs.mul_left K)
    intro n
    refine (setIntegral_mono_of_nonneg (fun v _ => norm_nonneg (f v)) (hb n) (hi n)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hB : 0 ≤ B n := by unfold B; positivity
    refine (mul_le_mul_of_nonneg_right (bracketShell_volume n).2 hB).trans ?_
    unfold B K
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hc.le,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact le_of_eq (by field_simp)

/-- Exact cancellation in the energy density after scaling y = x + v by D(V). -/
theorem energy_weight_eq (k : Kernel) (v : Vel) :
    bracket v ^ 2 * profile k v * width k v ^ (-2 : ℤ) =
      (bracket v ^ 2 * Real.log (Real.exp 1 + bracket v) ^ (41 / 40 : ℝ))⁻¹ := by
  have hV : 0 < bracket v := zero_lt_one.trans_le (bracket_ge_one v)
  have hL := log_bracket_pos v
  unfold profile width
  rw [one_div, mul_inv, mul_zpow, ← Real.rpow_mul_intCast hV.le,
    ← Real.rpow_mul_intCast hL.le, ← Real.rpow_neg hV.le, ← Real.rpow_neg hL.le,
    ← Real.rpow_ofNat (bracket v) 2]
  calc
    _ = bracket v ^ ((2 : ℝ) + -degree k + widthExponent k * ((-2 : ℤ) : ℝ)) *
        Real.log (Real.exp 1 + bracket v) ^ (-(9 / 10 : ℝ) + 1 / 16 * ((-2 : ℤ) : ℝ)) := by
      rw [Real.rpow_add hV, Real.rpow_add hV, Real.rpow_add hL]
      ring
    _ = _ := by
      rw [show (2 : ℝ) + -degree k + widthExponent k * ((-2 : ℤ) : ℝ) = -(2 : ℝ) by
        unfold degree widthExponent; push_cast; ring,
        show -(9 / 10 : ℝ) + 1 / 16 * ((-2 : ℤ) : ℝ) = -(41 / 40) by norm_num,
        Real.rpow_neg hV.le, Real.rpow_neg hL.le, Real.rpow_ofNat, mul_inv]

/-- Integrability of the velocity factor controlling both initial second moments. -/
theorem energy_weight_integrable (k : Kernel) :
    Integrable (fun v : Vel => bracket v ^ 2 * profile k v * width k v ^ (-2 : ℤ)) := by
  simp only [energy_weight_eq]
  exact integrable_critical_log (by norm_num)

end BoltzmannSoft.Plane
