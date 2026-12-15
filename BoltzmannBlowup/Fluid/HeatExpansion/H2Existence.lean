module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Duhamel

/-!
# Uniform local existence and uniqueness on bounded balls

For §2 (`sec:regular`, `eq:approx`) a single lifespan works on each
bounded ball of initial fluctuations at any starting time. In free
coordinates this follows from the Picard–Lindelöf theorem with uniform
Lipschitz and growth constants. `local_solution` and `Solves.unique`
transfer the result back to the original coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace BoltzmannBlowup.Fluid.H2.Dynamics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (D : Dynamics E) {ε a b : ℝ} {u v : ℝ → E}

private theorem uniform_picard (ε : ℝ) (R : ℝ≥0) :
    ∃ δ > (0:ℝ), ∀ a : ℝ, ∃ τ : Icc a (a+δ), τ.val = a ∧
      IsPicardLindelof (D.vector ε) τ 0 (R+1) R (D.lip ε (R+1) * (R+1)) (D.lip ε (R+1)) := by
  let L := D.lip ε (R+1) * (R+1)
  let δ := ((L:ℝ)+1)⁻¹
  have hd : 0 < δ := inv_pos.mpr (by positivity)
  refine ⟨δ,hd,fun a => ⟨⟨a,le_rfl,le_add_of_nonneg_right hd.le⟩,rfl,
    fun t _ => D.vector_lipschitz ε t (R+1),fun x _ => ?_,
    fun t _ _ hx => D.vector_bound ε t (R+1) hx,?_⟩⟩
  · exact ((D.vector_continuous ε).comp (continuous_id.prodMk continuous_const)).continuousOn
  · change (L:ℝ) * max (a + δ - a) (a-a) ≤ ((R+1 : ℝ≥0):ℝ) - R
    rw [sub_self,add_sub_cancel_left,max_eq_left hd.le,NNReal.coe_add,NNReal.coe_one,
      add_sub_cancel_left]
    exact (mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- A common positive lifespan, for every initial point of a fixed ball
and every starting time. -/
theorem local_solution [CompleteSpace E] (ε : ℝ) (R : ℝ≥0) :
    ∃ δ > (0:ℝ), ∀ (a : ℝ) (x : E), ‖x‖ ≤ R →
      ∃ u : ℝ → E, u a = x ∧ D.Solves ε u (Icc a (a+δ)) := by
  obtain ⟨δ,hd,hp⟩ := D.uniform_picard ε R
  refine ⟨δ,hd,fun a x hx => ?_⟩
  obtain ⟨τ,hτ,h⟩ := hp a
  have hm : D.shift (a/ε) x ∈ closedBall 0 (R:ℝ) := by simpa using hx
  obtain ⟨w,hw,hv⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt hm
  rw [hτ] at hw
  let u : ℝ → E := fun t => D.shift (-(t/ε)) (w t)
  have he : D.material ε u = w := by
    funext t
    rw [material,show u t = D.shift (-(t/ε)) (w t) by rfl,D.shift_add,add_neg_cancel,D.shift_zero]
  refine ⟨u,?_,⟨?_⟩⟩
  · change D.shift (-(a/ε)) (w a) = x
    rw [hw,D.shift_add,neg_add_cancel,D.shift_zero]
  · rw [he]
    exact hv

variable {D}

private theorem right_deriv (h : D.Solves ε u (Icc a b)) (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt (D.material ε u) (D.vector ε t (D.material ε u t)) (Ici t) t :=
  (h.deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

/-- Two solutions with the same starting value agree, without requiring
a preassigned common bound on their trajectories. -/
theorem Solves.unique (hu : D.Solves ε u (Icc a b)) (hv : D.Solves ε v (Icc a b))
    (h : u a = v a) : EqOn u v (Icc a b) := by
  have h₁ := hu.material_continuous
  have h₂ := hv.material_continuous
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂
  let R := (max A B).toNNReal
  have hR : max A B ≤ R := Real.le_coe_toNNReal _
  have ha (t) (ht : t ∈ Ico a b) : D.material ε u t ∈ closedBall 0 (R:ℝ) :=
    mem_closedBall_zero_iff.mpr
      ((hA t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans hR))
  have hb (t) (ht : t ∈ Ico a b) : D.material ε v t ∈ closedBall 0 (R:ℝ) :=
    mem_closedBall_zero_iff.mpr
      ((hB t (Ico_subset_Icc_self ht)).trans ((le_max_right _ _).trans hR))
  have he := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => closedBall 0 (R:ℝ)) (v := D.vector ε)
    (fun t _ => D.vector_lipschitz ε t R)
    h₁ (right_deriv hu) ha h₂ (right_deriv hv) hb (by simp only [material,h])
  exact fun t ht => (D.shift (t/ε)).injective (he ht)

/-- Uniqueness for the Duhamel equation on a closed interval. -/
theorem Mild.unique [CompleteSpace E] (hu : D.Mild ε u (Icc a b))
    (hv : D.Mild ε v (Icc a b)) (h : u a = v a) : EqOn u v (Icc a b) :=
  hu.solves.unique hv.solves h

end BoltzmannBlowup.Fluid.H2.Dynamics
