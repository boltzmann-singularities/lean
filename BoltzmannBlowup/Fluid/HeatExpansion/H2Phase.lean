module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Algebra

/-!
# Lifting the scalar H² estimate to velocity-valued fields

The two velocity factors in the estimate of §2 (`sec:regular`, `eq:approx`)
are integrated independently. Fubini gives `Core.product_slices` and
the velocity-space collision bound gives `Core.product_collision`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Core

variable {f g : Phase → ℝ} {l m : List Idx}

/-- Energy of the spatial slice at one velocity. -/
def spatialSq (f : Phase → ℝ) (v : Vel) := scalarSq (fun x => f (x,v))

/-- Integration of the spatial norm over velocities recovers the phase norm. -/
theorem spatial_integral (hf : Core f) :
    Integrable (spatialSq f) ∧ (∫ v, spatialSq f v) = coreSq f := by
  have hi (i : List Idx) (_ : i ∈ words 2) := (hf.square i).int.integral_prod_right
  have he : spatialSq f = fun v => ∑ i ∈ words 2, ∫ x, slot i f (x,v) ^ 2 := rfl
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (integral_prod_symm _ (hf.square i).int).symm

/-- Uniform control of the velocity norm at every spatial point. -/
theorem slice (hf : Core f) (x : Vel) :
    SquareBound volume (atX f x) (pointConstant * coreSq f) := by
  obtain ⟨hi,he⟩ := hf.spatial_integral
  refine SquareBound.of_le (hf.velocity x).continuous.measurable (hi.const_mul pointConstant)
    (ae_of_all _ fun v => pointwise (hf.spatial v) x) ?_
  rw [integral_const_mul,he]

private def kernel (l m : List Idx) (f g : Phase → ℝ) (p : Phase × Vel) :=
  slot l f (p.2,p.1.1) ^ 2 * slot m g (p.2,p.1.2) ^ 2

private theorem integrate_kernel (hf : Core f) (hg : Core g) (hl : l.length + m.length ≤ 2) :
    Integrable (kernel l m f g) (phaseVolume.prod volume) ∧
      (∫ p, kernel l m f g p ∂phaseVolume.prod volume) ≤
        scalarConstant * coreSq f * coreSq g := by
  let K := kernel l m f g
  let B (a : Phase) := scalarConstant * spatialSq f a.1 * spatialSq g a.2
  have hc : Continuous K :=
    (((hf.derivative l).continuous.comp (continuous_snd.prodMk continuous_fst.fst)).pow 2).mul
      (((hg.derivative m).continuous.comp (continuous_snd.prodMk continuous_fst.snd)).pow 2)
  have hn (p : Phase × Vel) : 0 ≤ K p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi (a : Phase) : Integrable (fun x => K (a,x)) :=
    scalar_integrable (hf.spatial a.1) (hg.spatial a.2) l m
  have hb (a : Phase) : (∫ x, K (a,x)) ≤ B a :=
    scalar_product (hf.spatial a.1) (hg.spatial a.2) hl
  obtain ⟨hi₁,he₁⟩ := hf.spatial_integral
  obtain ⟨hi₂,he₂⟩ := hg.spatial_integral
  have hB : Integrable B phaseVolume := (hi₁.const_mul scalarConstant).mul_prod hi₂
  have hK : Integrable (fun a => ∫ x, K (a,x)) phaseVolume := by
    refine hB.mono' hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hn _)]
    exact hb _
  have hint : Integrable K (phaseVolume.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact hK
  refine ⟨hint,?_⟩
  change (∫ p, K p ∂phaseVolume.prod volume) ≤ _
  rw [integral_prod _ hint]
  refine (integral_mono hK hB hb).trans_eq ?_
  unfold B phaseVolume
  rw [integral_prod_mul (fun v => scalarConstant * spatialSq f v) (spatialSq g),
    integral_const_mul,he₁,he₂]

/-- The product of squared velocity norms is integrable in space and bounded by
the two H² energies. This includes the mixed first derivatives. -/
theorem product_slices (hf : Core f) (hg : Core g) (hl : l.length + m.length ≤ 2) :
    Integrable (fun x => sliceEnergy (slot l f) x * sliceEnergy (slot m g) x) ∧
    (∫ x, sliceEnergy (slot l f) x * sliceEnergy (slot m g) x) ≤
      scalarConstant * coreSq f * coreSq g := by
  obtain ⟨hi,he⟩ := integrate_kernel hf hg hl
  have hv (x : Vel) : sliceEnergy (slot l f) x * sliceEnergy (slot m g) x =
      ∫ a, kernel l m f g (a,x) ∂phaseVolume :=
    (integral_prod_mul (fun v => slot l f (x,v) ^ 2) (fun w => slot m g (x,w) ^ 2)).symm
  simp_rw [hv]
  rw [integral_prod_symm _ hi] at he
  exact ⟨hi.integral_prod_right,he⟩

/-- A single product-rule term of the collision derivative satisfies the H² bound. -/
theorem product_collision (hf : Core f) (hg : Core g) (hl : l.length + m.length ≤ 2) :
    SquareBound phaseVolume (collision (slot l f) (slot m g))
      (4 * (scalarConstant * coreSq f * coreSq g)) := by
  obtain ⟨hi,he⟩ := hf.product_slices hg hl
  exact collision_square (hf.square l).meas (hg.square m).meas
    (hf.square l).atX_ae (hg.square m).atX_ae hi he

end Core

end BoltzmannBlowup.Fluid.H2
