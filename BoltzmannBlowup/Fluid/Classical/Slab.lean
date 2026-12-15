module

public import BoltzmannBlowup.Fluid.Classical.Pair

/-!
# Elementary operations on rapid families

Section 5, `eq:control`. Before passing to the limit we work with
rapidly decreasing smooth approximants on a compact time interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace Slab

variable {S : ℝ} {F G : Gas}

/-- Every slice of a rapid family has rapid decay. -/
theorem rapid (h : Slab S F) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Rapid (Function.uncurry (F t)) := by
  refine ⟨h.smooth t ht, fun m k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound m k
  exact ⟨C,hC,hc t ht⟩

/-- The zero family is rapid. -/
theorem zero (S : ℝ) : Slab S 0 := by
  refine ⟨fun _ _ => contDiff_const, fun m k => ⟨0,le_rfl,fun t _ z => ?_⟩, continuousOn_const⟩
  change bracket z.2 ^ k * ‖iteratedFDeriv ℝ m (0 : Phase → ℝ) z‖ ≤ 0
  simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero, le_refl]

/-- A constant family of rapid slices. -/
theorem stationary (S : ℝ) {f : Phase → ℝ} (h : Rapid f) :
    Slab S (fun _ x v => f (x,v)) := by
  refine ⟨fun _ _ => h.smooth, fun m k => ?_, (h.smooth.continuous.comp continuous_snd).continuousOn⟩
  obtain ⟨C,hC,hc⟩ := h.bound m k
  exact ⟨C,hC,fun _ _ => hc⟩

/-- Addition preserves the rapid estimates. -/
theorem add (h : Slab S F) (g : Slab S G) : Slab S (F + G) := by
  refine ⟨fun t ht => (h.smooth t ht).add (g.smooth t ht), fun m k => ?_,
    h.continuous.add g.continuous⟩
  obtain ⟨A,hA,ha⟩ := h.bound m k
  obtain ⟨B,hB,hb⟩ := g.bound m k
  refine ⟨A+B,by positivity,fun t ht z => ?_⟩
  change bracket z.2 ^ k * ‖iteratedFDeriv ℝ m
    (Function.uncurry (F t) + Function.uncurry (G t)) z‖ ≤ A+B
  rw [iteratedFDeriv_add_apply ((h.smooth t ht).of_le (by simp)).contDiffAt
    ((g.smooth t ht).of_le (by simp)).contDiffAt]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (pow_nonneg (bracket_pos _).le _)).trans ?_
  rw [mul_add]
  exact add_le_add (ha t ht z) (hb t ht z)

/-- Multiplication by a continuous function of time preserves the rapid estimates. -/
theorem scale (h : Slab S F) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 S)) :
    Slab S (fun t x v => c t * F t x v) := by
  refine ⟨fun t ht => (h.smooth t ht).const_smul (c t), fun m k => ?_,
    (hc.comp (s := Icc 0 S ×ˢ (univ : Set Phase)) continuousOn_fst (fun _ hp => hp.1)).mul h.continuous⟩
  obtain ⟨A,hA,ha⟩ := h.bound m k
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|B| * A,by positivity,fun t ht z => ?_⟩
  change bracket z.2 ^ k * ‖iteratedFDeriv ℝ m (c t • Function.uncurry (F t)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((h.smooth t ht).of_le (by simp)).contDiffAt,
    norm_smul, mul_left_comm]
  exact mul_le_mul ((hB t ht).trans (le_abs_self _)) (ha t ht z)
    (mul_nonneg (pow_nonneg (bracket_pos _).le _) (norm_nonneg _)) (abs_nonneg _)

/-- Subtraction preserves the rapid estimates. -/
theorem sub (h : Slab S F) (g : Slab S G) : Slab S (F - G) := by
  have hg : Slab S (-G) := by
    have hh := g.scale (c := fun _ => -1) continuousOn_const
    convert hh using 1
    funext t x v
    simp
  rw [sub_eq_add_neg]
  exact h.add hg

end Slab
end BoltzmannBlowup.Fluid.Classical
