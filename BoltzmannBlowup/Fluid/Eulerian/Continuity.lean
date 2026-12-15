module

public import BoltzmannBlowup.Fluid.Eulerian.Equation

/-!
# Continuity of the terms in the Eulerian equation

The joint C¹ assumption of `ClassicalSolution` in §1 (`eq:BE`, (1.1))
also controls the individual terms up to time zero. Theorems
`continuousOn_time` and `continuousOn_gradient` restrict the joint
differential to the corresponding directions. Theorem
`continuousOn_collision` then obtains continuity of the collision
operator from (1.1) without differentiating its integral.
-/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.ClassicalSolution

variable {ε T : ℝ} {F : Gas}

/-- The partial time derivative, taken on the right at zero, is jointly
continuous in time, position and velocity. -/
theorem continuousOn_time (hf : ClassicalSolution ε T F) :
    ContinuousOn (fun p : ℝ × Phase =>
      derivWithin (fun s => F s p.2.1 p.2.2) (Ico 0 T) p.1) (Ico 0 T ×ˢ univ) := by
  have hd := hf.joint.continuousOn_fderivWithin
    ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ) le_rfl
  refine (hd.clm_apply (continuousOn_const (c := ((1:ℝ),(0:Vel),(0:Vel))))).congr ?_
  rintro ⟨t,x,v⟩ ht
  have h := (hf.joint.differentiableOn one_ne_zero (t,x,v) ht).hasFDerivWithinAt
  exact (Eulerian.time_of_joint h).derivWithin (uniqueDiffOn_Ico _ _ _ ht.1)

/-- Joint continuity of the ordinary time derivative on the open slab. -/
theorem continuousOn_deriv (hf : ClassicalSolution ε T F) :
    ContinuousOn (fun p : ℝ × Phase => deriv (fun s => F s p.2.1 p.2.2) p.1)
      (Ioo 0 T ×ˢ univ) := by
  have hsub : Ioo (0:ℝ) T ×ˢ (univ : Set Phase) ⊆ Ico 0 T ×ˢ univ :=
    fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩
  refine (hf.continuousOn_time.mono hsub).congr ?_
  exact fun _ h => (derivWithin_of_mem_nhds (Ico_mem_nhds h.1.1 h.1.2)).symm

/-- Joint continuity of the spatial Fréchet derivative up to time zero. -/
theorem continuousOn_space (hf : ClassicalSolution ε T F) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun y => F p.1 y p.2.2) p.2.1)
      (Ico 0 T ×ˢ univ) := by
  let L := (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Vel Vel)
  have hd := hf.joint.continuousOn_fderivWithin
    ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ) le_rfl
  refine (hd.clm_comp (continuousOn_const (c := L))).congr ?_
  rintro ⟨t,x,v⟩ ht
  have h := (hf.joint.differentiableOn one_ne_zero (t,x,v) ht).hasFDerivWithinAt
  refine ContinuousLinearMap.ext fun w => ?_
  have hw := Eulerian.spatial_of_joint ht.1 h w
  rw [real_inner_comm, inner_gradient_left] at hw
  exact hw

/-- The gradient in position is jointly continuous up to time zero. -/
theorem continuousOn_gradient (hf : ClassicalSolution ε T F) :
    ContinuousOn (fun p : ℝ × Phase => gradient (fun y => F p.1 y p.2.2) p.2.1)
      (Ico 0 T ×ˢ univ) :=
  (InnerProductSpace.toDual ℝ Vel).symm.continuous.comp_continuousOn hf.continuousOn_space

/-- Joint continuity of the unweighted streaming term. -/
theorem continuousOn_transport (hf : ClassicalSolution ε T F) :
    ContinuousOn (fun p : ℝ × Phase => ⟪p.2.2, gradient (fun y => F p.1 y p.2.2) p.2.1⟫)
      (Ico 0 T ×ˢ univ) :=
  continuous_snd.snd.continuousOn.inner hf.continuousOn_gradient

/-- For positive Knudsen number the signed collision term itself is
jointly continuous, including on the initial slice. -/
theorem continuousOn_collision (hf : ClassicalSolution ε T F) (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × Phase => Q (F p.1 p.2.1) (F p.1 p.2.1) p.2.2)
      (Ico 0 T ×ˢ univ) := by
  refine ((continuousOn_const (c := ε^2)).mul (hf.continuousOn_time.add
    ((continuousOn_const (c := ε⁻¹)).mul hf.continuousOn_transport))).congr ?_
  rintro ⟨t,x,v⟩ ht
  change Q (F t x) (F t x) v = ε^2 * (derivWithin (fun s => F s x v) (Ico 0 T) t +
    ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫)
  rw [hf.pdeWithin ht.1, mul_inv_cancel_left₀ (pow_ne_zero 2 hε.ne')]

end BoltzmannBlowup.Fluid.ClassicalSolution
