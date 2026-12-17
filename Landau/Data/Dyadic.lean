module

public import Landau.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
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

/-!
# Logarithmic integrability in three dimensions

Section 1, after (1.2) (`eq:data`). We adapt the dyadic estimates
in `BoltzmannBlowup.Singularity.Shells` and `BoltzmannBlowup.Data.IntegralTest`
from `boltzmann-singularities/lean` (focusing, 7d12bcb). Integrable
upper bounds use shells in the bracket, covering the origin. The harmonic
lower bound uses disjoint annuli in the Euclidean norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter

namespace Landau

/-- The velocity shell with inner radius 2ⁿ and outer radius 2ⁿ⁺¹. -/
private def dyadicShell (n : ℕ) : Set Vel :=
  ball 0 ((2 : ℝ) ^ (n + 1)) \ ball 0 ((2 : ℝ) ^ n)

private theorem mem_dyadicShell {n : ℕ} {w : Vel} :
    w ∈ dyadicShell n ↔ ‖w‖ < (2 : ℝ) ^ (n + 1) ∧ (2 : ℝ) ^ n ≤ ‖w‖ := by
  simp only [dyadicShell, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt]

private theorem dyadicShell_disjoint {m n : ℕ} (h : m < n) :
    Disjoint (dyadicShell m) (dyadicShell n) := by
  refine Set.disjoint_left.mpr fun w hw hw' => ?_
  have hp : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) h
  exact (not_lt_of_ge (hp.trans (mem_dyadicShell.mp hw').2)) (mem_dyadicShell.mp hw).1

private theorem dyadicShell_volume (n : ℕ) :
    volume.real (dyadicShell n) = 7 * (Real.pi * 4 / 3) * ((2 : ℝ) ^ n) ^ 3 := by
  have hsub : ball (0 : Vel) ((2 : ℝ) ^ n) ⊆ ball 0 ((2 : ℝ) ^ (n + 1)) :=
    ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hvol (r : ℝ) (hr : 0 ≤ r) :
      volume.real (ball (0 : Vel) r) = r ^ 3 * (Real.pi * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  unfold dyadicShell
  have hfin : volume (ball (0 : Vel) ((2 : ℝ) ^ (n + 1))) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  rw [measureReal_sdiff hsub measurableSet_ball hfin, hvol ((2 : ℝ) ^ (n + 1)) (by positivity),
    hvol ((2 : ℝ) ^ n) (by positivity), pow_succ (2 : ℝ) n]
  ring

/-- A harmonic lower bound on dyadic shells prevents integrability. Values
inside the unit ball are unrestricted. No measurability assumption is needed. -/
theorem not_integrable_of_shell_lower {g : Vel → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ n : ℕ, ∀ w : Vel,
      (2 : ℝ) ^ n ≤ ‖w‖ → ‖w‖ < (2 : ℝ) ^ (n + 1) →
      c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 ≤ g w) : ¬ Integrable g := by
  intro hi
  have hm (n : ℕ) : MeasurableSet (dyadicShell n) :=
    measurableSet_ball.diff measurableSet_ball
  have hd : Pairwise (fun m n => Disjoint (dyadicShell m) (dyadicShell n)) := by
    intro m n h
    rcases lt_or_gt_of_ne h with hmn | hnm
    · exact dyadicShell_disjoint hmn
    · exact (dyadicShell_disjoint hnm).symm
  have hs : Summable (fun n => ∫ w in dyadicShell n, g w) :=
    (hasSum_integral_iUnion hm hd hi.integrableOn).summable
  let K : ℝ := 7 * (Real.pi * 4 / 3) * c
  have hK : 0 < K := by unfold K; positivity
  apply Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hs.div_const K)
  intro n
  simp only [Nat.cast_add, Nat.cast_one]
  apply (le_div_iff₀ hK).2
  calc
    ((n : ℝ) + 1)⁻¹ * K =
        ∫ _w in dyadicShell n, c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, dyadicShell_volume]
      unfold K
      field_simp
    _ ≤ ∫ w in dyadicShell n, g w := by
      refine setIntegral_mono_of_nonneg (fun _ _ => by positivity) ?_ hi.integrableOn
      intro w hw
      exact hg n w (mem_dyadicShell.mp hw).2 (mem_dyadicShell.mp hw).1

/-- The dyadic shell where the velocity bracket lies in [2ⁿ, 2ⁿ⁺¹). -/
private def bracketShell (n : ℕ) : Set Vel :=
  {v | (2 : ℝ) ^ n ≤ bracket v ∧ bracket v < (2 : ℝ) ^ (n+1)}

private theorem bracketShell_measurable (n : ℕ) : MeasurableSet (bracketShell n) := by
  have hm : Measurable bracket := by unfold bracket; fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

private theorem bracketShell_volume (n : ℕ) :
    volume (bracketShell n) ≠ ⊤ ∧
    volume.real (bracketShell n) ≤ ((2 : ℝ) ^ n) ^ 3 * (8 * (Real.pi * 4 / 3)) := by
  have hs : bracketShell n ⊆ ball (0 : Vel) ((2 : ℝ) ^ (n+1)) := by
    intro v hv
    rw [mem_ball, dist_zero_right]
    have h : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (by linarith)
    exact h.trans_lt hv.2
  have hf : volume (ball (0 : Vel) ((2 : ℝ) ^ (n+1))) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  refine ⟨((measure_mono hs).trans_lt hf.lt_top).ne, (measureReal_mono hs hf).trans ?_⟩
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity), pow_succ (2 : ℝ) n]
  exact le_of_eq (by ring)

private theorem shell_log_lower {n : ℕ} {v : Vel} (h : v ∈ bracketShell n) :
    ((n : ℝ) + 1) * (Real.log 2 / 2) ≤ L (bracket v) := by
  have hn := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n)
    (h.1.trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
  rw [Real.log_pow] at hn
  have h1 := Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right (zero_le_one.trans (one_le_bracket v)))
  rw [Real.log_exp] at h1
  unfold L
  linarith only [hn, h1, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The exact radial integrability test used for both the energy of the energy
and the squared second derivatives of the datum. -/
theorem integrable_critical_log {p : ℝ} (hp : 1 < p) :
    Integrable (fun v : Vel =>
      (bracket v ^ 3 * L (bracket v) ^ p)⁻¹) := by
  let f := fun v : Vel => (bracket v ^ 3 * L (bracket v) ^ p)⁻¹
  let c := Real.log 2 / 2
  let K := 8 * (Real.pi * 4 / 3) / c ^ p
  let B := fun n : ℕ => (((2 : ℝ) ^ n) ^ 3 * (((n : ℝ) + 1) * c) ^ p)⁻¹
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hm : Measurable f := by unfold f L bracket; fun_prop
  have hb (n : ℕ) (v : Vel) (hv : v ∈ bracketShell n) : ‖f v‖ ≤ B n := by
    have hL := L_pos (bracket_pos v).le
    have hV : 0 < bracket v := zero_lt_one.trans_le (one_le_bracket v)
    unfold f B
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (by positivity) hv.1 3)
      (Real.rpow_le_rpow (by positivity) (shell_log_lower hv) (zero_le_one.trans hp.le))
      (by positivity) (by positivity))
  have hi (n : ℕ) : IntegrableOn (fun _ : Vel => B n) (bracketShell n) :=
    integrableOn_const (bracketShell_volume n).1
  have hu : (⋃ n : ℕ, bracketShell n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (one_le_bracket v) (by norm_num : (1 : ℝ) < 2)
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

end Landau
