module

public import Landau.Conservation.LocalFlux
public import Landau.Linear.Mixed

/-!
# The local conservation laws in physical variables

Section 4.1, testing (1.1) (`eq:Landau`) at fixed position. The local
moments are differentiable in time, and their time derivatives cancel
the spatial divergences of their fluxes. Each law includes the initial
right derivative. The identities hold for the density, each component
of momentum and the kinetic energy.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Landau.Controlled

open Conservation

variable {ε T t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Continuity in time of each local moment on every pre-focusing slab. -/
theorem continuousOn_localMoment (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    ContinuousOn (fun t => localMoment (physical ε g) p t x) (Icc (0:ℝ) T) := by
  obtain ⟨A, _, hA⟩ := hg.local_control hT (norm_nonneg x)
  have hs : Icc (0:ℝ) T ⊆ Ico 0 1 := Icc_subset_Ico_right hT.2
  unfold localMoment
  refine continuousOn_of_dominated
    (fun _ ht => (hg.integrable_localMoment (hs ht) p x).aestronglyMeasurable)
    (fun t ht => .of_forall fun v => (hA t ht x le_rfl v).moment p)
    (integrable_Phi.const_mul A) ?_
  exact .of_forall fun v _ ht => continuousWithinAt_const.mul
    ((hg.hasDerivWithinAt_space_fixed (hs ht) x v).continuousWithinAt.mono hs)

/-- Continuity of the spatial flux divergence at a fixed position,
also as the initial time is approached from the right. -/
theorem continuousOn_localDivergence (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    ContinuousOn (fun t => localDivergence (physical ε g) p t x) (Icc (0:ℝ) T) := by
  obtain ⟨A, _, hA⟩ := hg.local_control hT (norm_nonneg x)
  have hs : Icc (0:ℝ) T ⊆ Ico 0 1 := Icc_subset_Ico_right hT.2
  have hc : ContinuousOn (fun t => ∫ v, p.test v * gradX (physical ε g) t x v v)
      (Icc (0:ℝ) T) := by
    refine continuousOn_of_dominated
      (fun _ ht => (hg.integrable_localTransport (hs ht) p x).aestronglyMeasurable)
      (fun t ht => .of_forall fun v => (hA t ht x le_rfl v).transport p)
      (integrable_Phi.const_mul A) ?_
    exact .of_forall fun v => continuousOn_const.mul (hg.continuousOn_gradX_apply hT x v v)
  exact hc.congr fun _ ht => hg.localDivergence_eq (hs ht) p x

/-- Integrability of the actual time derivative of the local moment
density before taking the velocity integral. -/
theorem integrable_localSlope (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    Integrable (fun v => p.test v * timeSlope (physical ε g) t x v) := by
  simp only [timeSlope, mul_sub]
  exact ((hg.slice ht x).integrable_collision p).sub (hg.integrable_localTransport ht p x)

/-- Testing the kinetic equation and using the local collision cancellation. -/
theorem integral_localSlope (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    (∫ v, p.test v * timeSlope (physical ε g) t x v) =
      -localDivergence (physical ε g) p t x := by
  simp only [timeSlope, mul_sub]
  rw [integral_sub ((hg.slice ht x).integrable_collision p)
    (hg.integrable_localTransport ht p x), (hg.slice ht x).collision_zero,
    zero_sub, hg.localDivergence_eq ht p x]

/-- Interior time derivative of a local moment. -/
theorem hasDerivAt_localMoment (ht : t ∈ Ioo (0:ℝ) 1) (p : Invariant) (x : Vel) :
    HasDerivAt (fun r => localMoment (physical ε g) p r x)
      (-localDivergence (physical ε g) p t x) t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hT' : T ∈ Ico (0:ℝ) 1 := ⟨ht.1.le.trans htT.le, hT⟩
  obtain ⟨A, _, hA⟩ := hg.local_control hT' (norm_nonneg x)
  let F := fun r v => p.test v * physical ε g r x v
  let G := fun r v => p.test v * timeSlope (physical ε g) r x v
  have hn : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 htT
  have hm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) volume := by
    filter_upwards [Ico_mem_nhds ht.1 ht.2] with r hr
    exact (hg.integrable_localMoment hr p x).aestronglyMeasurable
  have hd (v : Vel) (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (fun s => F s v) (G r v) r := by
    have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.1.le, hr.2.trans hT⟩
    exact ((hg.hasDerivWithinAt_space_fixed hr' x v).hasDerivAt
      (Ico_mem_nhds hr.1 hr'.2)).const_mul _
  have hb (v : Vel) (r : ℝ) (hr : r ∈ Ioo 0 T) : ‖G r v‖ ≤ 2 * (A * Phi v) :=
    (hA r (Ioo_subset_Icc_self hr) x le_rfl v).slope p
  rw [← hg.integral_localSlope ht' p x]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hn hm
    (hg.integrable_localMoment ht' p x) (hg.integrable_localSlope ht' p x).aestronglyMeasurable
    (.of_forall hb) ((integrable_Phi.const_mul A).const_mul 2) (.of_forall hd)).2

/-- Derivative of a local moment throughout the pre-focusing interval,
including the right derivative at zero. -/
theorem hasDerivWithinAt_localMoment (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    HasDerivWithinAt (fun r => localMoment (physical ε g) p r x)
      (-localDivergence (physical ε g) p t x) (Ico 0 1) t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have hT' : T ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans htT.le, hT⟩
  have hu := hg.continuousOn_localMoment hT' p x
  have hv : ContinuousOn (fun t => -localDivergence (physical ε g) p t x) (Icc (0:ℝ) T) :=
    (hg.continuousOn_localDivergence hT' p x).neg
  have hn : Icc 0 T ∈ 𝓝[Ico 0 1] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)] with r hr hr'
    exact ⟨hr.1, le_of_lt hr'⟩
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin
    (Linear.hasDerivWithinAt_of_integral hv (fun s hs => ?_) ⟨ht.1,htT.le⟩) hn
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
  have hd (r : ℝ) (hr : r ∈ Ioo 0 s) :=
    hg.hasDerivAt_localMoment (show r ∈ Ioo (0:ℝ) 1 from ⟨hr.1, hr.2.trans_le hs.2 |>.trans hT⟩) p x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hu.mono hsub) hd ((hv.mono hsub).intervalIntegrable_of_Icc hs.1)
  rw [intervalIntegral.integral_of_le hs.1] at h
  rw [h, add_sub_cancel]

/-- Local mass, momentum and kinetic energy conservation in physical
coordinates, pointwise in space, for every time in [0,1). -/
theorem local_conservation (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    derivWithin (fun r => localMoment (physical ε g) p r x) (Ico 0 1) t +
      (∑ i, fderiv ℝ (localFlux (physical ε g) p t i) x (basisVec i)) = 0 := by
  rw [(hg.hasDerivWithinAt_localMoment ht p x).derivWithin (uniqueDiffOn_Ico _ _ _ ht)]
  exact neg_add_cancel _

end Landau.Controlled
