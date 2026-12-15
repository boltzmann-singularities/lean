module

public import BoltzmannBlowup.Fluid.Classical.Scaling

/-!
# Ordinary phase derivatives outside the focusing cone

Section 5, `eq:control`. On the region where the transported position
has length at least a fixed multiple of the velocity bracket, a bounded
family of commuting transformations realises every local phase shift.
There is therefore no loss of spatial weights in this region.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T S C c t R : ℝ} {F : Gas} {x v : Vel} {m : ℕ}

/-- Bounded motion and inverse Jacobian jets realising ordinary translations
on the exterior of the cone. -/
theorem exterior_chart (hε : 0 < ε) (hc : 0 < c) (T : ℝ) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Ico 0 T, ∀ x v,
      c * bracket v ≤ ‖Y ε T t x v‖ → ∃ a : Motion, a.Tame m M ∧
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun p => (a.r p ^ 3)⁻¹) 0‖ ≤ M) ∧
      ((moving a ε T t x).point v =ᶠ[𝓝 0] (fun p => (x,v) + p)) := by
  let K : Set Chart.Data := Metric.closedBall 0 1 ×ˢ
    (Icc 0 (T/ε) ×ˢ Metric.closedBall 0 c⁻¹)
  have hK : IsCompact K := (isCompact_closedBall ..).prod
    (isCompact_Icc.prod (isCompact_closedBall ..))
  obtain ⟨M,hM,hm⟩ := Chart.uniform hK (le_max_left 1 c⁻¹) m
  refine ⟨M,hM,fun t ht x v h => ?_⟩
  let y := Y ε T t x v
  let R := ‖y‖
  have hR : c ≤ R := (le_mul_of_one_le_right hc.le (one_le_bracket v)).trans h
  have hr := hc.trans_le hR
  let z : Chart.Data := (R⁻¹ • y,(T-t)/ε,R⁻¹ • v)
  have he : ‖z.1‖ = 1 := by
    change ‖R⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hz : z ∈ K := by
    refine ⟨Metric.mem_closedBall.mpr ?_,⟨?_,?_⟩,Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_zero_right,he]
    · exact div_nonneg (sub_nonneg.mpr ht.2.le) hε.le
    · exact div_le_div_of_nonneg_right (sub_le_self _ ht.1) hε.le
    · change dist (R⁻¹ • v) 0 ≤ c⁻¹
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, ← div_eq_mul_inv, le_div_iff₀ hc, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_le_bracket v) hc.le).trans h
  obtain ⟨ha,hi⟩ := hm z hz he R hr ((inv_anti₀ hc hR).trans (le_max_right ..))
  refine ⟨Chart.family z he R,ha,hi,Chart.exact_shift he hr ?_ ?_ rfl⟩
  · exact (smul_inv_smul₀ hr.ne' y).symm
  · exact (smul_inv_smul₀ hr.ne' v).symm

/-- Local translation identity with the Jacobian removed. -/
theorem ordinary_from_motion {a : Motion} {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : (moving a ε T t x).point v =ᶠ[𝓝 0] (fun p => (x,v) + p))
    {M D : ℝ} (hm : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun p => (a.r p ^ 3)⁻¹) 0‖ ≤ M)
    (hd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i ((moving a ε T t x).pull f v) 0‖ ≤ D) :
    ‖iteratedFDeriv ℝ m f (x,v)‖ ≤ 2 ^ m * (M * D) := by
  have heq : (fun p => f ((x,v) + p)) =ᶠ[𝓝 0]
      (fun p => (a.r p ^ 3)⁻¹ * (moving a ε T t x).pull f v p) := by
    filter_upwards [he] with p hp
    change f ((x,v) + p) =
      (a.r p ^ 3)⁻¹ * (a.r p ^ 3 * f ((moving a ε T t x).point v p))
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ (a.pos p).ne'),hp]
  have hs : ContDiff ℝ ∞ (fun p => (a.r p ^ 3)⁻¹) :=
    (a.smoothr.pow 3).inv (fun p => pow_ne_zero _ (a.pos p).ne')
  have hh := (heq.iteratedFDeriv ℝ m).eq_of_nhds
  rw [iteratedFDeriv_comp_add_left,add_zero] at hh
  rw [hh]
  exact product_bound' hs ((moving a ε T t x).smooth_pull hf v) m 0 hm hd

/-- Uniform ordinary derivative bound in the exterior. -/
theorem Scheme.exterior (q : Scheme ε T S F) (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T)
    (h : Estimates ε T S C) (hc : 0 < c) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∀ t ∈ Icc 0 S, ∀ x v,
      c * bracket v ≤ ‖Y ε T t x v‖ → ‖jet m (q.P n) t (x,v)‖ ≤ D * weight ε T t x v := by
  obtain ⟨M,hM,hm⟩ := exterior_chart hε hc T m
  obtain ⟨A,hA,ha⟩ := common_bound (m := m)
    (fun i _ => q.moving_bound_all (hS.trans hST.le) h hM i)
  have hM' := zero_le_one.trans hM
  have hA' := zero_le_one.trans hA
  refine ⟨2 ^ m * (M * A), by positivity, fun n t ht x v hY => ?_⟩
  obtain ⟨a,hat,hi,he⟩ := hm t ⟨ht.1,ht.2.trans_lt hST⟩ x v hY
  refine (ordinary_from_motion ((q.slab n).smooth t ht) he hi
    (D := A * weight ε T t x v) ?_).trans_eq (by ring)
  intro i him
  obtain ⟨B,hB,_,hb⟩ := ha i him
  exact (hb a (hat.mono him) n t ht).enlarge hB x v

end BoltzmannBlowup.Fluid.Classical
