module

public import BoltzmannBlowup.Fluid.LerayFlight.Defect

/-!
# Time cancellation from a static acoustic estimate

Summing the one-interval estimate and refining a fixed dyadic mesh
yields cancellation as the Knudsen number tends to zero. In the
Leray-limit argument of Remark 4 (`sec:conclude`), the defect need
not have any uniform integrability beyond its integral bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {U ε δ B a b : ℝ} {X Y E : ℝ → ℝ}

/-- Repeated bisection separates the accumulated endpoint errors
from the cost of the time-integrated error. -/
theorem Defect.subdivide (h : Defect U ε δ B X Y E)
    (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) (hab : a ≤ b) (m : ℕ) :
    |∫ t in Icc a b, X t * Y t| ≤ 2^m * (ε * (12*B^2)) +
      (b-a) * ((δ + (∫ t in Icc a b, E t) / 2^m) * B) := by
  induction m generalizing a b with
  | zero =>
    simpa only [pow_zero,one_mul,div_one] using h.local_bound ha hb hab
  | succ m ih =>
    let c := (a+b)/2
    have hac : a ≤ c := by unfold c; linarith only [hab]
    have hcb : c ≤ b := by unfold c; linarith only [hab]
    have hc : c ∈ Icc 0 U := ⟨ha.1.trans hac,hcb.trans hb.2⟩
    have hs := Icc_subset_Icc ha.1 hb.2
    rw [← join_intervals (h.product.mono_set hs) hac hcb]
    refine (abs_add_le _ _).trans ((add_le_add (ih ha hc hac) (ih hc hb hcb)).trans_eq ?_)
    rw [← join_intervals (h.int.mono_set hs) hac hcb,pow_succ]
    unfold c
    ring

/-- A fast scalar balance forces cancellation with its leading flux
in the time integral. The result holds for the full sequence. -/
theorem scalar_cancellation {e d : ℕ → ℝ} {x y w : ℕ → ℝ → ℝ} {C : ℝ}
    (hU : 0 ≤ U) (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, Defect U (e n) (d n) C (x n) (y n) (w n)) :
    Tendsto (fun n => ∫ t in Icc 0 U, x n t * y n t) atTop (𝓝 0) := by
  have hC := (h 0).bound
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have ht : Tendsto (fun m : ℕ => U*C^2 / 2^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const hη).exists
  have hv : Tendsto (fun n => 2^m * (e n * (12*C^2)) + U * ((d n + C / 2^m) * C))
      atTop (𝓝 (U*C^2 / 2^m)) := by
    have hlim := ((he.mul_const (12*C^2)).const_mul ((2:ℝ)^m)).add
      (((hd.add_const (C/2^m)).mul_const C).const_mul U)
    convert hlim using 2
    ring_nf
  filter_upwards [hv.eventually_lt_const hm] with n hn
  rw [Real.dist_eq,sub_zero]
  refine ((h n).subdivide ⟨le_rfl,hU⟩ ⟨hU,le_rfl⟩ hU m).trans_lt ?_
  rw [sub_zero]
  refine lt_of_le_of_lt ?_ hn
  gcongr
  exact (h n).cost


end BoltzmannBlowup.Fluid.LerayFlight
