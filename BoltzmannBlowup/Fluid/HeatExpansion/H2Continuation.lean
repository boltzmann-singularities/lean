module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Existence

/-!
# Continuation and blow-up alternative

A solution of the §2 fluctuation equation (`sec:regular`, `eq:approx`)
extends across a finite endpoint whenever its H² norm stays bounded.
In fact `Mild.blowup` shows that the norm tends to infinity along the
full interval if there is no extension. The argument uses a uniform
lifespan on every ball and uniqueness on each overlap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace BoltzmannBlowup.Fluid.H2.Dynamics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {D : Dynamics E} {ε a b s T : ℝ} {u v : ℝ → E} {I J : Set ℝ}

/-- The material equation is local in time, including at interval endpoints. -/
theorem Solves.local_deriv (h : D.Solves ε u I) {t : ℝ} (ht : t ∈ J)
    (hI : I ∈ 𝓝[J] t) (he : v =ᶠ[𝓝[J] t] u) :
    HasDerivWithinAt (D.material ε v) (D.vector ε t (D.material ε v t)) J t := by
  have hu : D.material ε v =ᶠ[𝓝[J] t] D.material ε u :=
    he.mono fun x hx => congrArg (D.shift (x/ε)) hx
  rw [hu.eq_of_nhdsWithin ht]
  exact ((h.deriv t (mem_of_mem_nhdsWithin ht hI)).mono_of_mem_nhdsWithin hI
    ).congr_of_eventuallyEq_of_mem hu ht

/-- A compatible continuation past the right endpoint. -/
def Extends (D : Dynamics E) (ε a T : ℝ) (u : ℝ → E) : Prop :=
  ∃ b > T, ∃ v : ℝ → E, D.Mild ε v (Icc a b) ∧ EqOn v u (Ico a T)

variable [CompleteSpace E]

/-- A continuous mild solution on a half-open interval obeys the material equation. -/
theorem Mild.solves_Ico (h : D.Mild ε u (Ico a T)) : D.Solves ε u (Ico a T) := by
  refine ⟨fun t ht => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_between ht.2
  have hsub : Icc a s ⊆ Ico a T := fun x hx => ⟨hx.1,hx.2.trans_lt hs'⟩
  have hm : D.Mild ε u (Icc a s) :=
    ⟨h.continuous.mono hsub,fun _ _ hr hk => h.integral _ _ hr (hk.trans hsub)⟩
  refine hm.solves.local_deriv ht ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)]
    with x hx hxs
  exact ⟨hx.1,le_of_lt hxs⟩

/-- Uniqueness on the overlap allows the two trajectories to be pasted. -/
theorem Solves.glue (hu : D.Solves ε u (Ico a T)) (hv : D.Solves ε v (Icc s b))
    (hs : s ∈ Ico a T) (hb : T < b) (he : u s = v s) : D.Extends ε a T u := by
  have hh (t) (ht : t ∈ Ico s T) : u t = v t := by
    have h₁ : Icc s t ⊆ Ico a T := fun x hx =>
      ⟨hs.1.trans hx.1,hx.2.trans_lt ht.2⟩
    have h₂ : Icc s t ⊆ Icc s b := Icc_subset_Icc le_rfl (ht.2.trans hb).le
    exact ((hu.mono h₁).unique (hv.mono h₂) he) ⟨ht.1,le_rfl⟩
  let w := fun t => if t < T then u t else v t
  have hw : D.Solves ε w (Icc a b) := by
    refine ⟨fun t ht => ?_⟩
    by_cases h : t < T
    · refine hu.local_deriv ht ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
          with x hx hx'
        exact ⟨hx.1,hx'⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx
        exact ite_eq_left hx
    · have hst := hs.2.trans_le (le_of_not_gt h)
      refine hv.local_deriv ht ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)]
          with x hx hx'
        exact ⟨le_of_lt hx',hx.2⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with x hx
        exact ite_eq_right_iff.mpr (fun hx' => hh x ⟨le_of_lt hx,hx'⟩)
  exact ⟨b,hb,w,hw.mild,fun t ht => ite_eq_left ht.2⟩

/-- Failure of continuation implies divergence of the norm at a finite endpoint. -/
theorem Mild.blowup (h : D.Mild ε u (Ico a T)) (ha : a < T)
    (hne : ¬ D.Extends ε a T u) : Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨δ,hd,hl⟩ := D.local_solution ε B.toNNReal
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self T hd))] with t ht hta htδ
  by_contra! hx
  obtain ⟨v,hv,hs⟩ := hl t (u t) (hx.le.trans (Real.le_coe_toNNReal B))
  exact hne (h.solves_Ico.glue hs ⟨le_of_lt hta,ht⟩ (sub_lt_iff_lt_add.mp htδ) hv.symm)

/-- In particular a bounded mild solution continues past the endpoint. -/
theorem Mild.continue_of_bounded (h : D.Mild ε u (Ico a T)) (ha : a < T)
    {B : ℝ} (hb : ∀ t ∈ Ico a T, ‖u t‖ ≤ B) : D.Extends ε a T u := by
  by_contra hne
  have hh := (h.blowup ha hne).eventually (eventually_gt_atTop B)
  have hs : ∀ᶠ t in 𝓝[<] T, t ∈ Ico a T := Ico_mem_nhdsLT ha
  obtain ⟨t,ht,ht'⟩ := (hh.and hs).exists
  exact (hb t ht').not_gt ht

end BoltzmannBlowup.Fluid.H2.Dynamics
