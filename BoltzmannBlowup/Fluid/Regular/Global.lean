module

public import BoltzmannBlowup.Fluid.Regular.Evolution

/-!
# Continuation by the fluctuation energy bound

In `sec:regular`, the comparison estimate is uniform on all closed
existence intervals. This supplies the a priori bound needed to remove
the truncation from the global characteristic construction. The resulting
family has all regularity, decay and continuity properties used later.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannBlowup.Fluid.Regular

/-- Velocity energy control of the fluctuation on every existence
interval, with a constant independent of the truncation level. -/
def UniformControl (ε S C : ℝ) (d : Gas) : Prop :=
  ∀ T ∈ Icc 0 S, ∀ B : ℝ, 0 ≤ B → ∀ q : Sample ε T B d, ∀ t ∈ Icc 0 T, ∀ x,
    Integrable (fun v => fluctuation ε q.H t x v ^ 2) ∧
      (∫ v, fluctuation ε q.H t x v ^ 2) ≤ C

variable {ε S C B : ℝ} {d : Gas} {H : ℝ → Material}

/-- An a priori fluctuation energy bound suffices for global continuation
on the prescribed interval, simultaneously over the parameter range. -/
theorem DataCore.evolution (hp : DataCore ε d) (hε : 0 < ε)
    (hC : 0 ≤ C) (hc : UniformControl ε S C d) :
    ∃ B H, Evolution ε S B d H := by
  obtain ⟨D,hD,hd⟩ := hp.start_bound
  let B := 2 * D * Real.exp (2 * growthRate ε C * S) + D + 1
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨H,hH,ht⟩ := truncated_solution ε S hB hD.le hp.start_cont hd
  refine ⟨B,H,hB,hH,ht,fun a ha => ?_⟩
  refine (ht a ha).unclip hB ?_ ?_ ?_
  · exact hp.positive a ha
  · intro z
    refine ((le_abs_self _).trans (hd _ ha z)).trans ?_
    unfold B
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  intro T hT hm z
  have hq := hc T hT B hB ⟨a,ha,H a,hm⟩
  have hb := hm.bound_of_energy hε hB hC hD.le (hd a ha) hq T ⟨hT.1,le_rfl⟩ z
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT.2
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (growthRate_nonneg ε hC)))
  refine ((le_abs_self _).trans hb).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*D)).trans ?_)
  unfold B
  rw [add_sub_cancel_right]
  exact le_add_of_nonneg_right hD.le

/-- Continuation of the preparation with a Maxwellian lower bound. -/
theorem Prepared.evolution (hp : Prepared ε d) (hε : 0 < ε)
    (hC : 0 ≤ C) (hc : UniformControl ε S C d) :
    ∃ B H, Evolution ε S B d H :=
  hp.core.evolution hε hC hc

/-- Time zero fluctuation at each preparation parameter. -/
theorem Evolution.initial (he : Evolution ε S B d H) (hε : 0 < ε) (hS : 0 ≤ S)
    (a : ℝ) (ha : a ∈ parameters ε) :
    fluctuation ε (H a) 0 = d a :=
  fluctuation_initial hε ((he.mild a ha).initial hS)

/-- The physical initial value. -/
theorem Evolution.physical_initial (he : Evolution ε S B d H)
    (hε : 0 < ε) (hS : 0 ≤ S) (a : ℝ) (ha : a ∈ parameters ε) (x v : Vel) :
    physical ε (H a) 0 x v = M v + ε * sqrtM v * d a x v := by
  rw [physical_expand hε,he.initial hε hS a ha]

/-- The properties of the regular gas used by the perturbation and
diagonal constructions. -/
theorem Evolution.regularFamily (he : Evolution ε S B d H) (hp : Prepared ε d)
    (hε : 0 < ε) (hS : 0 < S) : RegularFamily ε S (fun a => physical ε (H a)) := by
  have hb := he.nonneg
  refine ⟨fun a ha => (he.sample a ha).smooth hp hε hb hS,
    fun a ha _ ht => (hp.physical_diffs hε hb hS.le).smooth (he.sample a ha) ht,
    fun a ha _ ht => (he.mild a ha).physical_flow ht, ?_,?_,?_,?_,?_,
    he.dependence hp hε hS.le⟩
  · obtain ⟨c,C,hc,hC,h⟩ := he.gaussian hp
    refine ⟨c,C,hc,hC,fun a ha t ht x v => ?_⟩
    obtain ⟨h₁,h₂⟩ := h a ha t ht x v
    exact ⟨(mul_le_mul_of_nonneg_left (thermalTail_le hc v) hc.le).trans h₁,h₂⟩
  · obtain ⟨c,_,hc,_,h⟩ := he.gaussian hp
    exact fun a ha t ht x v => (mul_pos hc (M_pos v)).trans_le (h a ha t ht x v).1
  · intro n k
    obtain ⟨A,hA,ha⟩ := hp.physical_velocity_jets hε hb hS.le n k
    exact ⟨A,hA,fun a hm => ha (he.sample a hm)⟩
  · intro n k
    obtain ⟨A,hA,ha⟩ := hp.physical_decay_jets hε hb hS.le n k
    exact ⟨A,hA,fun a hm => ha (he.sample a hm)⟩
  · obtain ⟨A,hA,ha⟩ := hp.spatial hε hb hS.le
    exact ⟨A,hA,fun a hm => ha (he.sample a hm)⟩

end BoltzmannBlowup.Fluid.Regular
