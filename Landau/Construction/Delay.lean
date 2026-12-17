module

public import Landau.Construction.Estimates
public import Landau.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic.FieldSimp

/-!
# The delayed and spatially truncated problem

Section 3.1, equation (3.3) (`eq:delay`). The phase-space cut-off is one
on the closed ball of radius n for the product norm and vanishes outside
the open ball of radius 2n. Only the input density is delayed. In particular
the translation in `cutMatrix` always uses the current remaining time.
The solution properties and the estimates on them are kept separate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau

/-- The retarded time, extended to all real inputs for convenience. -/
def delay (n : ℕ) (t : ℝ) : ℝ := max (t - 1 / (n : ℝ)) 0

/-- The endpoint to which the nth approximation is constructed. -/
def horizon (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

/-- A smooth bump with radii one and two, also used in the kernel splitting. -/
def unitBump {E : Type*} [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The cut-off χ(q) = χ₀(q/n) in (3.3). -/
def cutoff (n : ℕ) (q : Phase) : ℝ := (unitBump (E := Phase)) ((n : ℝ)⁻¹ • q)

/-- The diffusion matrix with the square cut-off, allowing a general bump. -/
def cutMatrix (χ : Phase → ℝ) (s : ℝ) (h : Phase → ℝ) (q : Phase) : Mat :=
  χ q ^ 2 • diffusion s h q

/-- Right-hand side of (3.3). Both occurrences of h refer to the same delayed slice. -/
def delayedRhs (ε : ℝ) (n : ℕ) (g : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  ε * (diffuse (1 - t) (cutMatrix (cutoff n) (1 - t) (g (delay n t)) q) (g t) q +
    8 * Real.pi * cutoff n q ^ 2 * g (delay n t) q ^ 2)

/-- Properties required of an approximating solution, before the estimates of §3.2. -/
structure Approximation (ε : ℝ) (n : ℕ) (T : ℝ) (g : ℝ → Phase → ℝ) : Prop where
  /-- A positive amplitude. -/
  pos : 0 < ε
  /-- The approximation index starts at one. -/
  index_pos : 0 < n
  /-- A pre-focusing time slab. -/
  time : T ∈ Ico (0 : ℝ) 1
  /-- Smooth spatial slices and continuous derivatives up to the endpoints. -/
  smooth : Linear.SpatiallySmooth 0 T g
  /-- The differentiated right-hand sides are continuous even across the joins. -/
  rhs_smooth : Linear.SpatiallySmooth 0 T (delayedRhs ε n g)
  /-- Initial conditions. -/
  initial_eq : g 0 = initial
  /-- The increment has support in a fixed compact set on this slab. -/
  outside : ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Phase, 2 * n ≤ ‖q‖ → g t q = initial q
  /-- Positivity at every point on the slab. -/
  positive : ∀ t ∈ Icc (0 : ℝ) T, ∀ q, 0 < g t q
  /-- The delayed equation, with one-sided derivatives on the boundary of the slab. -/
  equation : ∀ t ∈ Icc (0 : ℝ) T, ∀ q,
    HasDerivWithinAt (fun r => g r q) (delayedRhs ε n g t q) (Icc 0 T) t

/-- A delayed time is always in the preceding interval. -/
theorem delay_mem (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : delay n t ∈ Icc 0 t :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) ht⟩

/-- The delay is continuous, including at the first join. -/
@[fun_prop] theorem continuous_delay (n : ℕ) : Continuous (delay n) := by
  unfold delay
  fun_prop

/-- Each approximation ends strictly before the focusing time. -/
theorem horizon_mem (n : ℕ) : horizon n ∈ Ico (0 : ℝ) 1 := by
  unfold horizon
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp)), sub_lt_self _ (by positivity)⟩

/-- The end times exhaust the entire pre-focusing interval. -/
theorem tendsto_horizon : Tendsto horizon atTop (𝓝 1) := by
  have ht := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1
  unfold horizon
  simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht

/-- Range of the spatial cut-off. -/
theorem cutoff_mem (n : ℕ) (q : Phase) : cutoff n q ∈ Icc (0 : ℝ) 1 :=
  ⟨(unitBump (E := Phase)).nonneg, (unitBump (E := Phase)).le_one⟩

/-- Smoothness of the cut-off on all of phase space. -/
theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  (unitBump (E := Phase)).contDiff.comp (show ContDiff ℝ ∞ (fun q : Phase => (n : ℝ)⁻¹ • q) by fun_prop)

/-- The cut-off is identically one on the inner ball. -/
theorem cutoff_eq_one {n : ℕ} (hn : 0 < n) {q : Phase} (hq : ‖q‖ ≤ n) : cutoff n q = 1 := by
  unfold cutoff
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hn' : 0 < (n : ℝ) := by positivity
  exact (inv_mul_le_iff₀ hn').mpr (by simpa [unitBump] using hq)

/-- The cut-off is zero at and beyond twice the inner radius. -/
theorem cutoff_eq_zero {n : ℕ} (hn : 0 < n) {q : Phase} (hq : 2 * n ≤ ‖q‖) :
    cutoff n q = 0 := by
  unfold cutoff
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hn' : 0 < (n : ℝ) := by positivity
  exact (le_inv_mul_iff₀ hn').mpr (by simpa [unitBump, mul_comm] using hq)

end Landau
