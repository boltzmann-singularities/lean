module

public import BoltzmannSoft.Plane.Collision.Geometry
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Tactic.Ring

/-!
# The pointwise weighted iteration for (2.4)

Zero extension outside the time slab permits passage to the limit on the
full product space. The convergence estimate is pointwise in phase space
including the stationary characteristic.

§2.2, `eq:map` (2.4). Main declaration `weighted_iteration`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace BoltzmannSoft.Plane

/-- Joint Borel measurability in time, position and velocity. -/
def BorelGas (f : Gas) : Prop :=
  Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)

/-- Nonnegative Borel densities bounded by a multiple of the envelope in (2.5). -/
def GasBall (k : Kernel) (R : ℝ) (f : Gas) : Prop :=
  BorelGas f ∧ ∀ t x v, f t x v ∈ Set.Icc 0 (R * envelope k t x v)

/-- The weighted supremum of the absolute difference is at most the stated radius. -/
def GasGap (k : Kernel) (D : ℝ) (f g : Gas) : Prop :=
  ∀ t x v, |f t x v - g t x v| ≤ D * envelope k t x v

/-- The iterates of a map on densities, starting from zero. -/
def picard (T : Gas → Gas) : ℕ → Gas
  | 0 => fun _ _ _ => 0
  | n + 1 => T (picard T n)

/-- A uniform factor of 1/2 suffices for both convergence and the explicit
rate. The self-map and contraction are used only for Borel representatives. -/
theorem weighted_iteration (k : Kernel) {R : ℝ} (hR : 0 ≤ R) (T : Gas → Gas)
    (hm : ∀ f, GasBall k R f → GasBall k R (T f))
    (hc : ∀ f g, GasBall k R f → GasBall k R g → ∀ D : ℝ, 0 ≤ D →
      GasGap k D f g → GasGap k (D / 2) (T f) (T g)) :
    ∃ f, GasBall k R f ∧ T f = f ∧
      (∀ t x v, Tendsto (fun n => picard T n t x v) atTop (𝓝 (f t x v))) ∧
      ∀ n, GasGap k (2 * R * (1 / 2) ^ n) (picard T n) f := by
  have hb (n : ℕ) : GasBall k R (picard T n) := by
    induction n with
    | zero =>
      refine ⟨measurable_const, fun t x v => ⟨le_rfl, ?_⟩⟩
      exact mul_nonneg hR (mul_nonneg (profile_pos k v).le (Real.exp_pos _).le)
    | succ n ih => exact hm _ ih
  have hstep (n : ℕ) : GasGap k (R * (1 / 2) ^ n) (picard T n) (picard T (n+1)) := by
    induction n with
    | zero =>
      intro t x v
      have h := (hb 1).2 t x v
      change |0 - picard T 1 t x v| ≤ _
      rw [zero_sub, abs_neg, abs_of_nonneg h.1, pow_zero, mul_one]
      exact h.2
    | succ n ih =>
      rw [show R * (1 / 2 : ℝ) ^ (n + 1) = R * (1 / 2) ^ n / 2 by ring]
      exact hc _ _ (hb n) (hb (n+1)) _ (by positivity) ih
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  have hs (t : ℝ) (x v : Vel) (n : ℕ) :
      dist (picard T n t x v) (picard T (n+1) t x v) ≤
        R * envelope k t x v * (1 / 2) ^ n := by
    rw [Real.dist_eq, mul_right_comm]
    exact hstep n t x v
  have hex (t : ℝ) (x v : Vel) : ∃ a, Tendsto (fun n => picard T n t x v) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hhalf (hs t x v))
  choose f hf using hex
  have hfB : GasBall k R f := by
    refine ⟨?_, fun t x v => isClosed_Icc.mem_of_tendsto (hf t x v)
      (Eventually.of_forall fun n => (hb n).2 t x v)⟩
    exact measurable_of_tendsto_metrizable (f := fun (n : ℕ) (z : ℝ × Vel × Vel) =>
      picard T n z.1 z.2.1 z.2.2) (fun n => (hb n).1)
      (tendsto_pi_nhds.mpr fun z => hf z.1 z.2.1 z.2.2)
  have hrate (n : ℕ) : GasGap k (2 * R * (1 / 2) ^ n) (picard T n) f := by
    intro t x v
    rw [← Real.dist_eq]
    refine (dist_le_of_le_geometric_of_tendsto _ _ hhalf (hs t x v) (hf t x v) n).trans_eq ?_
    ring
  refine ⟨f, hfB, ?_, hf, hrate⟩
  funext t x v
  have ha : Tendsto (fun n => picard T (n+1) t x v) atTop (𝓝 (f t x v)) :=
    (hf t x v).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun n : ℕ => 2 * R * (1 / 2 : ℝ) ^ n / 2 * envelope k t x v)
      atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hhalf).const_mul
      (2 * R)).div_const 2).mul_const (envelope k t x v)
  have he : |f t x v - T f t x v| ≤ 0 :=
    le_of_tendsto_of_tendsto (ha.sub_const (T f t x v)).abs hz
      (Eventually.of_forall fun n => hc _ _ (hb n) hfB _ (by positivity) (hrate n) t x v)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

end BoltzmannSoft.Plane
