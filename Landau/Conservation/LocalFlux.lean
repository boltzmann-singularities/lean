module

public import Landau.Conservation.LocalBounds
public import Landau.Uniqueness.Equivariance

/-!
# The velocity moments and their spatial fluxes

Section 4.1, local laws for (1.1) (`eq:Landau`). The differentiated
fluxes are genuine derivatives of absolutely convergent velocity
integrals. Summing over the three spatial coordinates gives precisely
the integral of the tested transport term.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau

namespace Conservation

/-- The local mass, momentum component or kinetic energy density. -/
def localMoment (f : Gas) (p : Invariant) (t : ℝ) (x : Vel) : ℝ :=
  ∫ v, p.test v * f t x v

/-- The i-th component of the flux of a local moment. -/
def localFlux (f : Gas) (p : Invariant) (t : ℝ) (i : Fin 3) (x : Vel) : ℝ :=
  ∫ v, p.test v * v i * f t x v

/-- The spatial divergence of the moment flux. -/
def localDivergence (f : Gas) (p : Invariant) (t : ℝ) (x : Vel) : ℝ :=
  ∑ i, fderiv ℝ (localFlux f p t i) x (basisVec i)

/-- Integrand in the spatial differential of the i-th flux component. -/
def fluxDifferential (f : Gas) (p : Invariant) (t : ℝ) (i : Fin 3) (x v : Vel) :
    Vel →L[ℝ] ℝ := (p.test v * v i) • gradX f t x v

/-- Reconstruct the tested transport term from the three diagonal entries. -/
theorem sum_fluxDifferential (f : Gas) (p : Invariant) (t : ℝ) (x v : Vel) :
    (∑ i, fluxDifferential f p t i x v (basisVec i)) = p.test v * gradX f t x v v := by
  calc
    _ = p.test v * gradX f t x v (∑ i, v i • basisVec i) := by
      simp only [fluxDifferential, smul_apply, smul_eq_mul, map_sum, map_smul,
        Finset.mul_sum, mul_assoc]
    _ = _ := by rw [Uniqueness.basis_sum]

end Conservation

namespace Controlled

open Conservation

variable {ε T t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Velocity continuity of the full spatial differential. -/
theorem continuous_gradX (ht : t ∈ Ico (0:ℝ) 1) (x : Vel) :
    Continuous (gradX (physical ε g) t x) := by
  have h := ((hg.smooth_physical ht).fderiv_right (m := ∞) (by simp)).continuous
  have he : gradX (physical ε g) t x = fun v =>
      (fderiv ℝ (fun z : Phase => physical ε g t z.1 z.2) (x,v)).comp
        (ContinuousLinearMap.inl ℝ Vel Vel) :=
    funext fun v => (hg.hasFDerivAt_space ht x v).fderiv
  rw [he]
  exact (h.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const

/-- Time continuity of the directional derivative, including the initial
endpoint of any compact pre-focusing slab. -/
theorem continuousOn_gradX_apply (hT : T ∈ Ico (0:ℝ) 1) (x v w : Vel) :
    ContinuousOn (fun t => gradX (physical ε g) t x v w) (Icc (0:ℝ) T) := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Phase) ℝ ![(w,0)]).continuous
    |>.comp_continuousOn ((hg.joint_physical hT 1).comp (f := fun r => (r,x,v)) (by fun_prop)
      (fun _ hr => ⟨hr, trivial⟩))
  refine h.congr fun r hr => ?_
  rw [gradX, (hg.hasFDerivAt_space ⟨hr.1, hr.2.trans_lt hT.2⟩ x v).fderiv]
  exact (iteratedFDeriv_one_apply ![(w,0)]).symm

/-- Absolute convergence of the local moment in velocity. -/
theorem integrable_localMoment (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    Integrable (fun v => p.test v * physical ε g t x v) := by
  obtain ⟨A, _, hA⟩ := hg.local_control ht (norm_nonneg x)
  exact (integrable_Phi.const_mul A).mono'
    (p.continuous_test.mul (hg.slice ht x).smooth.continuous).aestronglyMeasurable
    (.of_forall fun v => (hA t ⟨ht.1, le_rfl⟩ x le_rfl v).moment p)

/-- Absolute convergence of each spatial flux in velocity. -/
theorem integrable_localFlux (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (i : Fin 3) (x : Vel) :
    Integrable (fun v => p.test v * v i * physical ε g t x v) := by
  obtain ⟨A, _, hA⟩ := hg.local_control ht (norm_nonneg x)
  have hc : Continuous (fun v : Vel => p.test v * v i) :=
    p.continuous_test.mul (PiLp.continuous_apply _ _ _)
  exact (integrable_Phi.const_mul A).mono'
    (hc.mul (hg.slice ht x).smooth.continuous).aestronglyMeasurable
    (.of_forall fun v => (hA t ⟨ht.1, le_rfl⟩ x le_rfl v).flux p i)

/-- Absolute convergence of the spatial flux derivative, in operator norm. -/
theorem integrable_fluxDifferential (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant)
    (i : Fin 3) (x : Vel) :
    Integrable (fluxDifferential (physical ε g) p t i x) := by
  obtain ⟨A, _, hA⟩ := hg.local_control ht (norm_nonneg x)
  have hc : Continuous (fun v : Vel => p.test v * v i) :=
    p.continuous_test.mul (PiLp.continuous_apply _ _ _)
  exact (integrable_Phi.const_mul A).mono'
    (hc.smul (hg.continuous_gradX ht x)).aestronglyMeasurable
    (.of_forall fun v => (hA t ⟨ht.1, le_rfl⟩ x le_rfl v).flux_deriv p i)

/-- Differentiation in the full spatial variable under the velocity integral. -/
theorem hasFDerivAt_localFlux (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (i : Fin 3) (x : Vel) :
    HasFDerivAt (localFlux (physical ε g) p t i)
      (∫ v, fluxDifferential (physical ε g) p t i x v) x := by
  obtain ⟨A, _, hA⟩ := hg.local_control ht (show 0 ≤ ‖x‖ + 1 by positivity)
  have hn : {z : Vel | ‖z‖ < ‖x‖ + 1} ∈ 𝓝 x :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y v => p.test v * v i * physical ε g t y v)
    (F' := fluxDifferential (physical ε g) p t i) hn
    (.of_forall fun y => (hg.integrable_localFlux ht p i y).aestronglyMeasurable)
    (hg.integrable_localFlux ht p i x) (hg.integrable_fluxDifferential ht p i x).aestronglyMeasurable
    ?_ (integrable_Phi.const_mul A) ?_
  · exact .of_forall fun v y hy => (hA t ⟨ht.1,le_rfl⟩ y (le_of_lt hy) v).flux_deriv p i
  · exact .of_forall fun v y _ =>
      (hg.hasFDerivAt_space ht y v).differentiableAt.hasFDerivAt.const_mul (p.test v * v i)

/-- The tested transport term is integrable on every velocity slice. -/
theorem integrable_localTransport (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    Integrable (fun v => p.test v * gradX (physical ε g) t x v v) := by
  obtain ⟨A, _, hA⟩ := hg.local_control ht (norm_nonneg x)
  exact (integrable_Phi.const_mul A).mono'
    (p.continuous_test.mul ((hg.continuous_gradX ht x).clm_apply continuous_id)).aestronglyMeasurable
    (.of_forall fun v => (hA t ⟨ht.1, le_rfl⟩ x le_rfl v).transport p)

/-- The divergence of the spatial flux is the tested transport integral. -/
theorem localDivergence_eq (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (x : Vel) :
    localDivergence (physical ε g) p t x =
      ∫ v, p.test v * gradX (physical ε g) t x v v := by
  have hi (i : Fin 3) := hg.integrable_fluxDifferential ht p i x
  have hj (i : Fin 3) :
      Integrable (fun v => fluxDifferential (physical ε g) p t i x v (basisVec i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).integrable_comp (hi i)
  simp only [localDivergence, (hg.hasFDerivAt_localFlux ht p _ x).fderiv,
    ContinuousLinearMap.integral_apply (hi _)]
  rw [← integral_finsetSum _ (fun i _ => hj i)]
  simp only [sum_fluxDifferential]

end Controlled
end Landau
