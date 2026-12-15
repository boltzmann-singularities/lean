module

public import BoltzmannBlowup.Fluid.Capped.Spatial
public import BoltzmannBlowup.Fluid.Capped.Limit

/-!
# Propagation of spatial localisation

The approximation for Remark 4 (`sec:conclude`) propagates the joint
space-velocity decay with four spatial and seven velocity powers. At
each collision the weaker-weight Lipschitz estimate is paired with
the uniform twelve-power estimate to absorb long free flights.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n A B D K U t : ℝ} {d : Vel → Vel → ℝ} {F : Gas}

/-- The mixed estimate after displacement by the initial free flight. -/
theorem Spatial.free (hd : Spatial d) (h : Data d) (hε : 0 < ε) (hU : 0 ≤ U) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t ∈ Icc 0 U, ∀ y v, |d y v - M v| ≤
      D * (bracket (freeX ε t y v) ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := hd
  obtain ⟨B,hm,hb⟩ := h.common
  have hB := hm.pos
  have hi := flightCost_pos hε hU
  refine ⟨(C+(B+B))*flightCost ε U + 1,le_add_of_nonneg_left (by positivity),
    fun t ht y v => ?_⟩
  have hy := bracket_pos y
  have hv := bracket_pos v
  have hx := bracket_pos (freeX ε t y v)
  rw [← mul_assoc]
  refine le_trans (flight_spatial (y := y) (v := v) hε ((abs_of_nonneg ht.1).le.trans ht.2)
    (by positivity : 0 ≤ C+(B+B)) ?_ ?_) ?_
  · refine (hc y v).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine ((hb y).difference hm le_rfl v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)
  · gcongr
    exact le_add_of_nonneg_right zero_le_one

/-- Uniform spatial bound on the jump deviation after any allowed flight. -/
def LocalRate (ε n U B K : ℝ) : Prop :=
  ∀ {f : Vel → ℝ}, Slice B f → Slice B M → ∀ {D : ℝ}, 1 ≤ D → ∀ y : Vel,
    (∀ z, |f z - M z| ≤ D * bracket y ^ (-(4:ℝ)) * bracket z ^ (-(7:ℝ))) →
    ∀ {t : ℝ}, |t| ≤ U → ∀ v, |jump ε n f v - jump ε n M v| ≤
      K * D * (bracket (freeX ε t y v) ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ)))

/-- Existence of a single rate valid for the whole slab. -/
theorem local_rate (hε : 0 < ε) (hn : 0 < n) (hU : 0 ≤ U) (hB : 0 < B) :
    ∃ K, 0 < K ∧ LocalRate ε n U B K := by
  obtain ⟨L,hL,hl⟩ := jump_lipschitz hε hn hB (by norm_num : (3:ℝ) < 7)
    (by norm_num : (7:ℝ) ≤ 12)
  let P := L + (growth ε n * B + growth ε n * B)
  have hg := growth_pos hε hn
  have hc := flightCost_pos hε hU
  have hP : 0 < P := by unfold P; positivity
  refine ⟨P * flightCost ε U, by positivity, ?_⟩
  intro f hf hm D hD y hy t ht v
  have hD' := zero_lt_one.trans_le hD
  have hy' := bracket_pos y
  have hv := bracket_pos v
  rw [← mul_assoc, mul_right_comm P]
  refine flight_spatial hε ht (by positivity) ?_ ?_
  · refine (hl hf hm (by positivity : 0 ≤ D * bracket y ^ (-(4:ℝ))) hy v).trans ?_
    rw [← mul_assoc L]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hf.jump_nonneg hε hn _), abs_of_nonneg (hm.jump_nonneg hε hn _)]
    refine (add_le_add (hf.jump_bound hε hn v) (hm.jump_bound hε hn v)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hL.le).trans
      (le_mul_of_one_le_right hP.le hD)) (by positivity)

private theorem spatial_step (h : Slab U B F) (hm : Slab U B reference)
    (hε : 0 < ε) (hn : 0 < n) (hD : 1 ≤ D) (hK : 0 < K) (hk : LocalRate ε n U B K)
    (ht : t ∈ Icc 0 U) (y v : Vel)
    (hi : |d y v - M v| ≤ D * (bracket (freeX ε t y v) ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ))))
    (hb : ∀ s ∈ Icc 0 U, ∀ x v, |F s x v - M v| ≤
      major D K s * bracket x ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ))) :
    |respond ε n d F t (freeX ε t y v) v - M v| ≤
      major D K t * bracket (freeX ε t y v) ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ)) := by
  have hD' := zero_lt_one.trans_le hD
  have hx := bracket_pos (freeX ε t y v)
  have hv := bracket_pos v
  have hj : respond ε n Moments.equilibrium reference t (freeX ε t y v) v = M v := by
    rw [respond_M (hm.slice t ht 0) ε hn ht.1]
    rfl
  have hI := (h.forcing_integrable hε hn ht y v).sub (hm.forcing_integrable hε hn ht y v)
  conv_lhs => rw [← hj, h.respond_sub hm hε hn ht]
  rw [mul_assoc (major _ _ _)]
  refine comparison_abs (frequency_pos hε hn).le ht.1 hD'.le (by positivity) hi hI ?_
  intro s hs
  have hu := Icc_subset_Icc le_rfl ht.2 hs
  have hts : |t-s| ≤ U := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (sub_le_self t hs.1).trans ht.2
  have hl := hk (h.slice s hu (freeX ε s y v)) (hm.slice s hu 0)
    (hD.trans (le_major hD'.le hK.le hs.1)) _ (hb s hu _) hts v
  rw [Mild.freeX_add,sub_add_cancel] at hl
  change |(forcing ε n F - forcing ε n reference) s (freeX ε s y v) v| ≤ _
  rw [forcing_abs]
  exact mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

/-- Spatial localisation of the actual global solution on each finite interval. -/
theorem Approaches.spatial (hf : Approaches ε n d F) (h : Setup ε n A d)
    (hd : Spatial d) (U : ℝ) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v - M v| ≤ C * bracket x ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ)) := by
  obtain ⟨D,hD,hi⟩ := hd.free h.data h.knudsen hU
  obtain ⟨K,hK,hk⟩ := local_rate h.knudsen h.cap hU (h.slab U 0).pos
  have hD' := zero_lt_one.trans_le hD
  have hb (j : ℕ) : ∀ t ∈ Icc 0 U, ∀ x v, |iterate ε n d j t x v - M v| ≤
      major D K t * bracket x ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ)) := by
    induction j with
    | zero =>
      intro t ht x v
      change |M v - M v| ≤ _
      rw [sub_self,abs_zero]
      have := bracket_pos x
      have := bracket_pos v
      have := major_pos hD' K t
      positivity
    | succ j ih =>
      intro t ht x v
      rw [← back ε t x v]
      exact spatial_step (h.slab U j) (h.reference_slab U) h.knudsen h.cap hD hK hk ht
        (freeX ε (-t) x v) v (hi t ht _ v) ih
  refine ⟨major D K U,major_pos hD' _ _, fun t ht x v => ?_⟩
  refine (le_of_tendsto ((hf t ht.1 x v).sub_const (M v)).abs
    (Eventually.of_forall fun j => hb j t ht x v)).trans ?_
  have hx := bracket_pos x
  have hv := bracket_pos v
  gcongr
  exact major_mono hD'.le hK.le ht.2

end BoltzmannBlowup.Fluid.Capped
