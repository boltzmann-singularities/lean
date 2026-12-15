module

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
# Dyadic obstruction to integrability

Section 2, first paragraph. Instead of integrating the radial power-log
tail directly, compare on disjoint dyadic shells with a harmonic series.
The comparison uses the exact three-dimensional volume of each shell.

§2.6, `eq:sing` (1.3). Main declaration `not_integrable_of_shell_lower`.
-/

@[expose] public section

open MeasureTheory Metric

namespace BoltzmannBlowup

/-- Three-dimensional Euclidean space for the dyadic velocity decomposition. -/
private abbrev Velocity3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity shell with inner radius 2ⁿ and outer radius 2ⁿ⁺¹. -/
private noncomputable def dyadicShell (n : ℕ) : Set Velocity3 :=
  ball 0 ((2 : ℝ) ^ (n + 1)) \ ball 0 ((2 : ℝ) ^ n)

private theorem mem_dyadicShell {n : ℕ} {w : Velocity3} :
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
  have hsub : ball (0 : Velocity3) ((2 : ℝ) ^ n) ⊆ ball 0 ((2 : ℝ) ^ (n + 1)) :=
    ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hvol (r : ℝ) (hr : 0 ≤ r) :
      volume.real (ball (0 : Velocity3) r) = r ^ 3 * (Real.pi * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  unfold dyadicShell
  have hfin : volume (ball (0 : Velocity3) ((2 : ℝ) ^ (n + 1))) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  rw [measureReal_sdiff hsub measurableSet_ball hfin, hvol ((2 : ℝ) ^ (n + 1)) (by positivity),
    hvol ((2 : ℝ) ^ n) (by positivity), pow_succ (2 : ℝ) n]
  ring

/-- A harmonic lower bound on dyadic shells prevents integrability. Values
inside the unit ball are unrestricted. No measurability assumption is needed. -/
theorem not_integrable_of_shell_lower {g : EuclideanSpace ℝ (Fin 3) → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ n : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3),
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

end BoltzmannBlowup
