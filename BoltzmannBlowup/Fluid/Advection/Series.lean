module

public import BoltzmannBlowup.Fluid.Advection.Picard
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Termwise differentiation of the temperature series

For §2 (`sec:regular`), `Series.bounded` proves spatial smoothness,
joint continuity and all supremum bounds for the infinite sum.
`Series.source_sum` shows that the drift passes through the sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

/-- Summation at each time and position. -/
def total (F : ℕ → Scalar) : Scalar := fun t x => ∑' m, F m t x

/-- A numerical majorant for the terms of the temperature expansion. -/
theorem geometric (B : ℝ) : Summable (fun m : ℕ => B * (1/2 : ℝ)^m) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

namespace Series

variable {S t : ℝ} {F : ℕ → Scalar} {U : Field} {p : Scalar}

/-- Uniform summable majorant at a given spatial word. -/
theorem majorant (h : Series S F) (l : List Idx) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ m : ℕ, ∀ t ∈ Icc 0 S, ∀ x,
      ‖xDeriv l (F m t) x‖ ≤ b m := by
  obtain ⟨B,_,hb⟩ := h.estimate l.length
  refine ⟨_,geometric B,fun m t ht x => ?_⟩
  rw [Real.norm_eq_abs]
  exact hb m t ht l le_rfl x

/-- Summability on each time slice at each position. -/
theorem summable (h : Series S F) (ht : t ∈ Icc 0 S) (l : List Idx) (x : Vel) :
    Summable (fun m => xDeriv l (F m t) x) := by
  obtain ⟨_,hs,hb⟩ := h.majorant l
  exact hs.of_norm_bounded fun m => hb m t ht x

/-- The dominated spatial calculus applies to counting measure. -/
theorem controlled (h : Series S F) (ht : t ∈ Icc 0 S) :
    Controlled Measure.count (fun m => F m t) := by
  refine ⟨ae_of_all _ fun m => (h.regular m).smooth _ ht,
    fun x => (measurable_of_countable _).aestronglyMeasurable,fun l => ?_⟩
  obtain ⟨b,hs,hb⟩ := h.majorant l
  refine ⟨b,integrable_count_iff.mpr hs.norm,ae_of_all _ fun m x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hb m t ht x

private theorem count_total (h : Series S F) (ht : t ∈ Icc 0 S) (l : List Idx) :
    (fun x => ∫ m, xDeriv l (F m t) x ∂Measure.count) =
      fun x => ∑' m, xDeriv l (F m t) x := by
  funext x
  have hi := ((h.controlled ht).word l).integrable x
  rw [integral_countable hi]
  simp [measureReal_def]

/-- The limit of the spatial jets is the corresponding jet of the limit. -/
theorem formula (h : Series S F) (ht : t ∈ Icc 0 S) (l : List Idx) :
    xDeriv l (total F t) = fun x => ∑' m, xDeriv l (F m t) x := by
  have he : total F t = fun x => ∫ m, F m t x ∂Measure.count := (h.count_total ht []).symm
  rw [he,(h.controlled ht).formula]
  exact h.count_total ht l

/-- The infinite sum is a spatial multiplier on the whole slab. -/
theorem bounded (h : Series S F) : Bounded S (total F) := by
  refine ⟨fun _ t ht => ?_,fun l => ?_⟩
  · have he : total F t = fun x => ∫ m, F m t x ∂Measure.count := (h.count_total ht []).symm
    rw [he]
    exact (h.controlled ht).contDiff
  · obtain ⟨b,hs,hb⟩ := h.majorant l
    have hc := continuousOn_tsum
      (fun m => (h.regular m).continuous l) hs (fun m z hz => hb m _ hz.1 z.2)
    refine ⟨fun _ => hc.congr ?_,max 0 (∑' m, b m),le_max_left ..,fun _ t ht x => ?_⟩
    · intro z hz
      exact congrFun (h.formula hz.1 l) z.2
    · change |xDeriv l (total F t) x| ≤ _
      rw [h.formula ht l,← Real.norm_eq_abs]
      have hn := (h.summable ht l x).norm
      exact (norm_tsum_le_tsum_norm hn).trans
        ((hn.tsum_le_tsum (fun m => hb m t ht x) hs).trans (le_max_right ..))

/-- The divergence-free drift is a continuous operation on this series. -/
theorem source_sum (h : Series S F) (hu : HydroSolution S U p) (ht : t ∈ Icc 0 S)
    (x : Vel) : source U (total F) t x = ∑' m, source U (F m) t x := by
  have hd (i : Idx) : HasSum (fun m => U t x i * D i (F m t) x)
      (U t x i * D i (total F t) x) := by
    rw [Pressure.D,h.formula ht]
    exact ((h.summable ht [i] x).hasSum.mul_left _)
  have he (m : ℕ) := source_value hu (bounded_of_regular (h.regular m)) ht x
  simp_rw [source_value hu h.bounded ht,he,Fin.sum_univ_three]
  exact (((hd 0).add (hd 1)).add (hd 2)).neg.tsum_eq.symm

/-- A summable bound for the sources, uniform on the slab. -/
theorem source_majorant (h : Series S F) (hu : HydroSolution S U p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ∀ t ∈ Icc 0 S, ∀ x,
      |source U (F m) t x| ≤ B * (1/2)^m := by
  obtain ⟨A,hA,ha⟩ := velocity_order hu 0
  obtain ⟨B,hB,hb⟩ := h.estimate 1
  refine ⟨3 * A * B,by positivity,fun m t ht x => ?_⟩
  rw [source_value hu (bounded_of_regular (h.regular m)) ht,abs_neg]
  have hk (i : Idx) : |U t x i * D i (F m t) x| ≤ A * (B * (1/2)^m) := by
    rw [abs_mul]
    exact mul_le_mul ((ha _ ht i).value x) (hb _ _ ht [i] le_rfl x) (abs_nonneg _) hA
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => hk i)).trans_eq ?_)
  rw [Fin.sum_univ_three]
  ring

end Series

end BoltzmannBlowup.Fluid.Thermal.Advection
