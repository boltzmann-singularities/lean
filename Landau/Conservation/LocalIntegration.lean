module

public import Landau.Conservation.LocalTail
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Testing local conservation with the spatial cut-off

Section 4.1, spatial integration by parts for (1.1) (`eq:Landau`).
For fixed velocity one transfers the spatial derivative from the
density to the cut-off. All products are integrable thanks to compact
spatial support and the uniform velocity estimates on bounded regions.
Fubini identifies the boundary term with the flux in the local laws.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau

namespace Conservation

/-- The tested moment after spatial truncation. -/
def cutoffMoment (f : Gas) (p : Invariant) (J t : ℝ) : ℝ :=
  ∫ x, spatialCutoff J x * localMoment f p t x

/-- The product of the cut-off and the tested transport density. -/
def cutoffTransport (f : Gas) (p : Invariant) (J t : ℝ) (z : Phase) : ℝ :=
  spatialCutoff J z.1 * (p.test z.2 * gradX f t z.1 z.2 z.2)

/-- The scalar product of the cut-off gradient with the local flux. -/
def boundaryFlux (f : Gas) (p : Invariant) (J t : ℝ) (x : Vel) : ℝ :=
  ∑ i, fderiv ℝ (spatialCutoff J) x (basisVec i) * localFlux f p t i x

variable {J : ℝ}

/-- Compact spatial support of the cut-off. -/
theorem spatialCutoff_compact (hJ : 0 < J) : HasCompactSupport (spatialCutoff J) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vel) (2 * J))
    (Function.support_subset_iff.mpr fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_ge fun h => hx (spatialCutoff_zero hJ h))

/-- The spatial cut-off is integrable by itself. -/
theorem integrable_spatialCutoff (hJ : 0 < J) : Integrable (spatialCutoff J) :=
  (spatialCutoff_smooth J).continuous.integrable_of_hasCompactSupport (spatialCutoff_compact hJ)

/-- A product with the cut-off is controlled by a local bound on the
outer ball alone. -/
theorem spatialCutoff_mul_le {x : Vel} {r A : ℝ} (hJ : 0 < J)
    (h : ‖x‖ ≤ 2 * J → ‖r‖ ≤ A) :
    ‖spatialCutoff J x * r‖ ≤ spatialCutoff J x * A := by
  by_cases hx : ‖x‖ ≤ 2 * J
  · rw [norm_mul, Real.norm_of_nonneg (spatialCutoff_mem J x).1]
    exact mul_le_mul_of_nonneg_left (h hx) (spatialCutoff_mem J x).1
  rw [spatialCutoff_zero hJ (le_of_not_ge hx), zero_mul, zero_mul, norm_zero]

private theorem cutoff_parts (hJ : 0 < J) {u : Vel → ℝ} (hu : ContDiff ℝ ∞ u) (v : Vel) :
    (∫ x, spatialCutoff J x * fderiv ℝ u x v) =
      -∫ x, fderiv ℝ (spatialCutoff J) x v * u x := by
  have hc := spatialCutoff_smooth J
  have hd := ((hc.fderiv_right (m := ∞) (by simp)).continuous).clm_apply
    (continuous_const (y := v))
  have hg := ((hu.fderiv_right (m := ∞) (by simp)).continuous).clm_apply
    (continuous_const (y := v))
  have hs := spatialCutoff_compact hJ
  have hs' : HasCompactSupport (fun x => fderiv ℝ (spatialCutoff J) x v) :=
    (hs.fderiv ℝ).comp_left (g := fun A : Vel →L[ℝ] ℝ => A v) rfl
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hd.mul hu.continuous).integrable_of_hasCompactSupport hs'.mul_right)
    ((hc.continuous.mul hg).integrable_of_hasCompactSupport hs.mul_right)
    ((hc.continuous.mul hu.continuous).integrable_of_hasCompactSupport hs.mul_right)
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)

end Conservation

namespace Controlled

open Conservation

variable {ε T t J : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Absolute phase integrability of the truncated local transport term. -/
theorem integrable_cutoffTransport (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 0 < J) :
    Integrable (cutoffTransport (physical ε g) p J t) (volume.prod volume) := by
  have hd : Continuous (fun z : Phase => gradX (physical ε g) t z.1 z.2 z.2) := by
    have h := ((hg.smooth_physical ht).fderiv_right (m := ∞) (by simp)).continuous
    simp only [gradX, (hg.hasFDerivAt_space ht _ _).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    exact h.clm_apply (continuous_snd.prodMk continuous_const)
  have hc : Continuous (cutoffTransport (physical ε g) p J t) :=
    ((spatialCutoff_smooth J).continuous.comp continuous_fst).mul
      ((p.continuous_test.comp continuous_snd).mul hd)
  obtain ⟨A, _, hA⟩ := hg.local_control ht (show 0 ≤ 2 * J by positivity)
  refine ((integrable_spatialCutoff hJ).mul_prod (integrable_Phi.const_mul A)).mono'
    hc.aestronglyMeasurable (.of_forall fun z => spatialCutoff_mul_le hJ ?_)
  exact fun hz => (hA t ⟨ht.1,le_rfl⟩ z.1 hz z.2).transport p

/-- The truncated local moment is absolutely integrable in position. -/
theorem integrable_cutoffMoment (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 0 < J) :
    Integrable (fun x => spatialCutoff J x * localMoment (physical ε g) p t x) := by
  let F := fun z : Phase => spatialCutoff J z.1 * (p.test z.2 * physical ε g t z.1 z.2)
  have hc : Continuous F := ((spatialCutoff_smooth J).continuous.comp continuous_fst).mul
    ((p.continuous_test.comp continuous_snd).mul (hg.smooth_physical ht).continuous)
  obtain ⟨A, _, hA⟩ := hg.local_control ht (show 0 ≤ 2 * J by positivity)
  have hi : Integrable F (volume.prod volume) :=
    ((integrable_spatialCutoff hJ).mul_prod (integrable_Phi.const_mul A)).mono'
      hc.aestronglyMeasurable (.of_forall fun z => spatialCutoff_mul_le hJ fun hz =>
        (hA t ⟨ht.1,le_rfl⟩ z.1 hz z.2).moment p)
  simpa only [F, integral_const_mul, localMoment] using hi.integral_prod_left

/-- Absolute integrability of the spatial divergence after truncation. -/
theorem integrable_cutoffDivergence (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 0 < J) :
    Integrable (fun x => spatialCutoff J x * localDivergence (physical ε g) p t x) := by
  simpa only [cutoffTransport, integral_const_mul, hg.localDivergence_eq ht] using
    (hg.integrable_cutoffTransport ht p hJ).integral_prod_left

/-- Spatial integration by parts for the divergence in the local laws. -/
theorem integral_cutoffDivergence (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    (∫ x, spatialCutoff J x * localDivergence (physical ε g) p t x) =
      -(∫ z, cutoffFlux (physical ε g) p J t z ∂volume.prod volume) := by
  have hJ' := zero_lt_one.trans_le hJ
  have hi := hg.integrable_cutoffTransport ht p hJ'
  have hj := hg.integrable_cutoffFlux ht p hJ
  have he : (∫ x, spatialCutoff J x * localDivergence (physical ε g) p t x) =
      ∫ z, cutoffTransport (physical ε g) p J t z ∂volume.prod volume := by
    rw [integral_prod _ hi]
    simp only [cutoffTransport, integral_const_mul, hg.localDivergence_eq ht]
  rw [he, integral_prod_symm _ hi, integral_prod_symm _ hj, ← integral_neg]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have hu : ContDiff ℝ ∞ (fun x => p.test v * physical ε g t x v) :=
    contDiff_const.mul ((hg.smooth_physical ht).comp (contDiff_id.prodMk contDiff_const))
  have hd (x : Vel) : fderiv ℝ (fun y => p.test v * physical ε g t y v) x =
      p.test v • gradX (physical ε g) t x v :=
    ((hg.hasFDerivAt_space ht x v).differentiableAt.hasFDerivAt.const_mul _).fderiv
  simpa only [hd, smul_apply, smul_eq_mul, cutoffTransport, cutoffFlux] using cutoff_parts hJ' hu v

/-- Coordinate form of the boundary flux at every position. -/
theorem integral_cutoffFlux_velocity (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant)
    (J : ℝ) (x : Vel) :
    (∫ v, cutoffFlux (physical ε g) p J t (x,v)) =
      boundaryFlux (physical ε g) p J t x := by
  let A := fderiv ℝ (spatialCutoff J) x
  have h (v : Vel) : cutoffFlux (physical ε g) p J t (x,v) =
      ∑ i, A (basisVec i) * (p.test v * v i * physical ε g t x v) := by
    have he : A v = ∑ i, v i * A (basisVec i) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using
        (congrArg A (Uniqueness.basis_sum v)).symm
    change A v * _ = _
    rw [he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => (hg.integrable_localFlux ht p i x).const_mul
    (A (basisVec i)))]
  simp only [boundaryFlux, localFlux, integral_const_mul, A]

/-- The boundary term is exactly the spatial integral of the cut-off
gradient contracted against the actual local flux vector. -/
theorem integral_cutoffFlux (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    (∫ z, cutoffFlux (physical ε g) p J t z ∂volume.prod volume) =
      ∫ x, boundaryFlux (physical ε g) p J t x := by
  rw [integral_prod _ (hg.integrable_cutoffFlux ht p hJ)]
  simp only [hg.integral_cutoffFlux_velocity ht]

end Controlled
end Landau
