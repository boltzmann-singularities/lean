module

public import Landau.Linear.Definitions
public import Mathlib.Tactic.Ring

/-!
# Time grid for the linear approximation

Section 3.1 (`eq:delay`) uses a linear equation on a fixed time slab.
An independent auxiliary grid is used inside that slab. A displacement
of radius `r` along one of three signed columns has time step `r² / 6`.
The estimate `grid_error` transfers local consistency at the grid nodes
to differences over arbitrary pairs of nodes, in both time directions.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Landau.Linear

/-- Time step for six equally weighted displacements. -/
def dt (r : ℝ) : ℝ := r ^ 2 / 6

/-- Time at the n-th node for the slab starting at a. -/
def node (a r : ℝ) (n : ℕ) : ℝ := a + n * dt r

/-- Index of the last grid node that is no later than t, for t ≥ a. -/
def tick (a r t : ℝ) : ℕ := ⌊(t - a) / dt r⌋₊

/-- Time projected to the preceding node. -/
def gridTime (a r t : ℝ) : ℝ := node a r (tick a r t)

variable {a b r s t : ℝ}

/-- The time step is positive for each positive displacement radius. -/
theorem dt_pos (hr : 0 < r) : 0 < dt r := by unfold dt; positivity

/-- At zero steps the time is exactly the left endpoint. -/
@[simp] theorem node_zero (a r : ℝ) : node a r 0 = a := by simp [node]

/-- Each step advances time by `dt r`. -/
theorem node_succ (a r : ℝ) (n : ℕ) : node a r (n + 1) = node a r n + dt r := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

/-- Node times never decrease. -/
theorem node_mono (a r : ℝ) : Monotone (node a r) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (show 0 ≤ dt r by unfold dt; positivity)) _

/-- Nodes are in the slab whenever they are below its right endpoint. -/
theorem node_mem {n : ℕ} (h : node a r n ≤ b) : node a r n ∈ Icc a b :=
  ⟨(node_zero a r).symm.trans_le (node_mono a r (Nat.zero_le n)), h⟩

/-- Projection fixes the initial time. -/
@[simp] theorem tick_self (a r : ℝ) : tick a r a = 0 := by simp [tick]

/-- Projection to the grid rounds downwards. -/
theorem gridTime_le (hr : 0 < r) (ht : a ≤ t) : gridTime a r t ≤ t := by
  have hdt := dt_pos hr
  have h := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hdt.le))
  unfold gridTime node tick
  linarith only [h]

/-- The projection error is strictly smaller than the time step. -/
theorem lt_gridTime_add_dt (hr : 0 < r) (a t : ℝ) : t < gridTime a r t + dt r := by
  have h := (div_lt_iff₀ (dt_pos hr)).mp (Nat.lt_floor_add_one ((t - a) / dt r))
  unfold gridTime node tick
  linarith only [h]

/-- Grid projection preserves membership of the slab. -/
theorem gridTime_mem (hr : 0 < r) (ht : t ∈ Icc a b) : gridTime a r t ∈ Icc a b :=
  node_mem ((gridTime_le hr ht.1).trans ht.2)

/-- The time step tends to zero with the displacement. -/
theorem tendsto_dt : Tendsto dt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h : Continuous dt := by unfold dt; fun_prop
  simpa [dt] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

/-- The grid times converge to the time under consideration, including
the right endpoint. -/
theorem tendsto_gridTime (ht : a ≤ t) :
    Tendsto (fun r => gridTime a r t) (𝓝[>] 0) (𝓝 t) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun r => t - dt r) (𝓝[>] 0) (𝓝 t) by
      simpa using tendsto_const_nhds.sub tendsto_dt (a := t)) tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (sub_lt_iff_lt_add.mpr (lt_gridTime_add_dt hr a t)).le
  · filter_upwards [self_mem_nhdsWithin] with r hr using gridTime_le hr ht

private theorem forward_error {u : ℕ → ℝ} {m n : ℕ} {A C : ℝ}
    (hmn : m ≤ n)
    (he : ∀ k, m ≤ k → k < n → |u (k + 1) - u k - dt r * A| ≤ C * dt r) :
    |u n - u m - (node a r n - node a r m) * A| ≤ C * (node a r n - node a r m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h₀ := abs_le.mp (ih fun k hk hk' => he k hk (Nat.lt_succ_of_lt hk'))
    have h₁ := abs_le.mp (he n hmn (Nat.lt_succ_self n))
    rw [node_succ]
    exact abs_le.mpr ⟨by linarith only [h₀.1, h₁.1], by linarith only [h₀.2, h₁.2]⟩

/-- Sum a local slope estimate over an interval in either time direction. -/
theorem grid_error {u : ℕ → ℝ} (a r : ℝ) (n m : ℕ) {A C : ℝ}
    (he : ∀ k, node a r k ∈ uIcc (node a r m) (node a r n) →
      |u (k + 1) - u k - dt r * A| ≤ C * dt r) :
    |u n - u m - (node a r n - node a r m) * A| ≤ C * |node a r n - node a r m| := by
  rcases le_total m n with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (node_mono a r h))]
    exact forward_error h fun k hkm hkn => he k
      (mem_uIcc.mpr (.inl ⟨node_mono _ _ hkm, node_mono _ _ hkn.le⟩))
  · rw [abs_sub_comm (node a r n), abs_of_nonneg (sub_nonneg.mpr (node_mono a r h)),
      ← abs_neg, show -(u n - u m - (node a r n - node a r m) * A) =
        u m - u n - (node a r m - node a r n) * A by ring]
    exact forward_error h fun k hkn hkm => he k
      (mem_uIcc.mpr (.inr ⟨node_mono _ _ hkn, node_mono _ _ hkm.le⟩))

end Landau.Linear
