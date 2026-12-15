module

public import BoltzmannBlowup.Fluid.Capped.Iteration
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of positive approximations

A Lipschitz constant in the bounded class on each finite slab gives
contraction with a time weight. All iterates are defined on the same
positive time axis, so their limit produces a single global solution
to the capped version of `eq:BE`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n A B D L U t : ℝ} {d : Vel → Vel → ℝ} {F G : Gas}

/-- Lipschitz data on the velocity class, with the full exponent. -/
structure Contract (ε n B L : ℝ) : Prop where
  /-- Positive scaling. -/
  knudsen : 0 < ε
  /-- Positive cap. -/
  cap : 0 < n
  /-- Positive Lipschitz constant. -/
  pos : 0 < L
  /-- The velocity Lipschitz estimate. -/
  bound : ∀ {f g}, Slice B f → Slice B g → ∀ {D : ℝ}, 0 ≤ D →
    (∀ v, |f v - g v| ≤ D * bracket v ^ (-(12:ℝ))) →
    ∀ v, |jump ε n f v - jump ε n g v| ≤ L * D * bracket v ^ (-(12:ℝ))

/-- Obtain the Lipschitz constant for a specified slab. -/
theorem Setup.contract (h : Setup ε n A d) (U : ℝ) :
    ∃ L, Contract ε n (major A (growth ε n) U) L := by
  obtain ⟨L,hL,hl⟩ := jump_lipschitz h.knudsen h.cap
    (major_pos h.background.pos (growth ε n) U) (by norm_num : (3:ℝ) < 12) le_rfl
  exact ⟨L,h.knudsen,h.cap,hL,hl⟩

/-- Half-contraction for the response in the exponential envelope. -/
theorem Contract.estimate (k : Contract ε n B L) (h : Slab U B F) (g : Slab U B G)
    (d : Vel → Vel → ℝ) (hD : 0 ≤ D)
    (hd : ∀ s ∈ Icc 0 U, ∀ x v, |F s x v - G s x v| ≤
      major D (2*L) s * bracket v ^ (-(12:ℝ)))
    (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
    |respond ε n d F t x v - respond ε n d G t x v| ≤
      major (D/2) (2*L) t * bracket v ^ (-(12:ℝ)) := by
  have hε := k.knudsen
  have hn := k.cap
  have hv : 0 ≤ bracket v ^ (-(12:ℝ)) := Real.rpow_nonneg (bracket_pos _).le _
  have hi := (h.forcing_integrable hε hn ht (freeX ε (-t) x v) v).sub
    (g.forcing_integrable hε hn ht (freeX ε (-t) x v) v)
  rw [← back ε t x v, h.respond_sub g hε hn ht]
  refine comparison_abs (frequency_pos hε hn).le ht.1 (by positivity) hv
    (by rw [sub_self, abs_zero]; positivity) hi ?_
  intro s hs
  have hu := Icc_subset_Icc le_rfl ht.2 hs
  let y := freeX ε s (freeX ε (-t) x v) v
  have hD' : 0 ≤ major D (2*L) s := mul_nonneg hD (Real.exp_pos _).le
  have hj := k.bound (h.slice s hu y) (g.slice s hu y) hD' (hd s hu y) v
  change |forcing ε n F s y v - forcing ε n G s y v| ≤ _
  rw [forcing, forcing, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hj.trans_eq (by unfold major; ring)) (Real.exp_pos _).le

/-- The bound on successive differences decays geometrically. -/
theorem Setup.difference (h : Setup ε n A d)
    (k : Contract ε n (major A (growth ε n) U) L) (j : ℕ) :
    ∀ t ∈ Icc 0 U, ∀ x v, |iterate ε n d j t x v - iterate ε n d (j+1) t x v| ≤
      major (2 * major A (growth ε n) U * (1/2)^j) (2*L) t * bracket v ^ (-(12:ℝ)) := by
  have hB := major_pos h.background.pos (growth ε n) U
  have hL := k.pos
  induction j with
  | zero =>
    intro t ht x v
    rw [pow_zero, mul_one]
    have h₀ := ((h.slab U 0).slice t ht x).decay le_rfl v
    have h₁ := ((h.slab U 1).slice t ht x).decay le_rfl v
    refine ((abs_sub _ _).trans (add_le_add h₀ h₁)).trans ?_
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_major (by positivity) (by positivity) ht.1)
      (Real.rpow_nonneg (bracket_pos _).le _)
  | succ j ih =>
    rw [show 2 * major A (growth ε n) U * (1 / 2) ^ (j+1) =
      2 * major A (growth ε n) U * (1 / 2) ^ j / 2 by ring]
    exact k.estimate (h.slab U j) (h.slab U (j+1)) d (by positivity) ih

private theorem geo (h : Setup ε n A d)
    (k : Contract ε n (major A (growth ε n) U) L) (ht : t ∈ Icc 0 U) (x v : Vel) (j : ℕ) :
    dist (iterate ε n d j t x v) (iterate ε n d (j+1) t x v) ≤
      major (2 * major A (growth ε n) U) (2*L) t * bracket v ^ (-(12:ℝ)) * (1/2)^j := by
  rw [Real.dist_eq]
  exact (h.difference k j t ht x v).trans_eq (by unfold major; ring)

/-- Pointwise convergence on the entire positive time axis. -/
def Approaches (ε n : ℝ) (d : Vel → Vel → ℝ) (F : Gas) : Prop :=
  ∀ t ≥ 0, ∀ x v, Tendsto (fun j => iterate ε n d j t x v) atTop (𝓝 (F t x v))

/-- Existence of the global pointwise limit. -/
theorem Setup.converges (h : Setup ε n A d) : ∃ F, Approaches ε n d F := by
  have hs (t : ℝ) (x v : Vel) : ∃ b, 0 ≤ t →
      Tendsto (fun j => iterate ε n d j t x v) atTop (𝓝 b) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨L,k⟩ := h.contract t
      obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric _ _
          (by norm_num : (1/2:ℝ) < 1) (geo h k ⟨ht,le_rfl⟩ x v))
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose F hf using hs
  exact ⟨F,fun t ht x v => hf t x v ht⟩

/-- Quantitative convergence in the exponentially weighted velocity class. -/
theorem Approaches.rate (hf : Approaches ε n d F) (h : Setup ε n A d)
    (k : Contract ε n (major A (growth ε n) U) L) (j : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
    |iterate ε n d j t x v - F t x v| ≤
      major (4 * major A (growth ε n) U * (1/2)^j) (2*L) t * bracket v ^ (-(12:ℝ)) := by
  rw [← Real.dist_eq]
  exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ) < 1)
    (geo h k ht x v) (hf t ht.1 x v) j).trans_eq (by unfold major; ring)

end BoltzmannBlowup.Fluid.Capped
