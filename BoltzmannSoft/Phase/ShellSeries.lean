module

public import BoltzmannSoft.Phase.ShellContinuity
public import BoltzmannSoft.Phase.Overlap

/-!
# Arbitrary finite sums of velocity pieces

Theorem 1 (`theo:main`), §2.4. The theorem `partial_bound` combines
the critical estimates for a single h_R and the bounded overlap
inequality in the original phase Fourier coordinates. In
`partial_continuous` each partial sum is continuous as an H^s*
valued map into the Hilbert space of weighted transforms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannSoft.Regular BoltzmannSoft.Helmholtz BoltzmannSoft.PhaseDifference
open scoped FourierTransform

namespace BoltzmannSoft.VelocityPartition

variable {k : Kernel} {d S t : ℝ} {f : Gas}

/-- A finite partial sum in physical coordinates over any set of radii. -/
def partialSum (f : Gas) (I : Finset ℕ) (t : ℝ) (z : Phase) : ℝ :=
  ∑ i ∈ I, localized f i t z

/-- At most three Euclidean pieces contribute at any phase point. -/
theorem field_overlap (f : Gas) (t : ℝ) (I : Finset ℕ) (x : EuclideanPhase) :
    (active (fun i => field f i t) I x).card ≤ 3 := by
  apply overlap (v := x.ofLp.2)
  intro i hi
  by_contra h
  apply (mem_active.mp hi).2
  rw [field,localized_zero f i t h,Complex.ofReal_zero]

/-- Each partial sum is measurable. -/
theorem partial_measurable (hf : PreFocus k d f) (hT : S < 1) (ht : t ∈ Icc (0:ℝ) S)
    (I : Finset ℕ) : Measurable (partialSum f I t) :=
  Finset.measurable_fun_sum _ fun i _ => (localized_smooth hf hT ht i).continuous.measurable

/-- Each partial sum is absolutely integrable, including the empty sum. -/
theorem partial_integrable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (I : Finset ℕ) :
    Integrable (partialSum f I t) (volume.prod volume) :=
  integrable_finsetSum _ fun i _ => (localized_mass hf hd hs hS hT ht i).1

/-- The complex Euclidean representative of a finite sum. -/
theorem partial_euclidean (f : Gas) (I : Finset ℕ) (t : ℝ) :
    (fun x : EuclideanPhase => (partialSum f I t x.ofLp : ℂ)) =
    fun x => ∑ i ∈ I, field f i t x := by
  funext x
  rw [partialSum, Complex.ofReal_sum]
  rfl

/-- Uniform control for every finite sum of pieces in Euclidean coordinates. -/
theorem partial_euclidean_bound (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Finset ℕ, ∀ t ∈ Icc 0 S,
      Integrable (energy (sobolevIndex k) (fun x => ∑ i ∈ I, field f i t x)) ∧
      (∫ ξ, energy (sobolevIndex k) (fun x => ∑ i ∈ I, field f i t x) ξ) ≤
        C * ∑ i ∈ I, mass f S i := by
  have hpre := preFocus hf hd hs
  obtain ⟨C,hC,h⟩ := field_critical hf hd hs hS hT
  let B := overlapConstant (sobolevIndex k) (Module.finrank ℝ EuclideanPhase) 3
  have hB : 0 < B := by unfold B overlapConstant; positivity
  refine ⟨B*C,by positivity,fun I t ht => ?_⟩
  have h₂ (i : ℕ) : Integrable (fun z => ‖field f i t z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (field_regular hpre hT ht i).integrable.aestronglyMeasurable).mp
      (field_memLp hpre hT ht i)
  have hl : 1 ≤ 2 * sobolevIndex k := by linarith only [(sobolev_index_bounds k).1]
  have hu : 2 * sobolevIndex k ≤ 9 := by linarith only [(sobolev_index_bounds k).2]
  obtain ⟨hi,hb⟩ := sobolev_overlap hl hu (field_overlap f t I)
    (fun i _ => (field_regular hpre hT ht i).integrable) (fun i _ => h₂ i)
    (fun i _ => (h i t ht).1)
  refine ⟨hi,hb.trans ?_⟩
  rw [mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i t ht).2) hB.le

/-- For any partial sum, its H^s* norm squared is bounded by a constant
times the sum of the corresponding A_R, uniformly in time. -/
theorem partial_bound (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Finset ℕ, ∀ t ∈ Icc 0 S,
      IntegrablePhaseSobolev (sobolevIndex k) (partialSum f I t) ∧
      (∫ p, phaseWeight (sobolevIndex k) p * ‖realPhaseFourier (partialSum f I t) p‖ ^ 2
        ∂volume.prod volume) ≤ C * ∑ i ∈ I, mass f S i := by
  obtain ⟨C,hC,h⟩ := partial_euclidean_bound hf hd hs hS hT
  refine ⟨C,hC,fun I t ht => ?_⟩
  have hi := partial_integrable hf hd hs hS hT ht I
  have hm := (partial_measurable (preFocus hf hd hs) hT ht I).complex_ofReal
  have h₂ : MemLp (partialSum f I t) 2 (volume.prod volume) :=
    memLp_finsetSum I (fun i _ => (localized_sobolev hf hd hs hS hT i ht).2.1)
  refine ⟨⟨hi,h₂,(phase_energy_iff hm hi.ofReal _).mpr ?_⟩,?_⟩
  · rw [partial_euclidean]
    exact (h I t ht).1
  · unfold realPhaseFourier
    rw [phase_energy_eq hm hi.ofReal,partial_euclidean]
    exact (h I t ht).2

/-- Sobolev membership of each finite sum. -/
theorem partial_sobolev (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (I : Finset ℕ) (ht : t ∈ Icc (0:ℝ) S) :
    IntegrablePhaseSobolev (sobolevIndex k) (partialSum f I t) := by
  obtain ⟨_,_,h⟩ := partial_bound hf hd hs hS hT
  exact (h I t ht).1

/-- The transform of a partial sum is the corresponding sum of the transforms. -/
theorem partial_transform (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (I : Finset ℕ) (ht : t ∈ Icc (0:ℝ) S) (p : Phase) :
    realPhaseFourier (partialSum f I t) p = ∑ i ∈ I, realPhaseFourier (localized f i t) p := by
  have hp := preFocus hf hd hs
  have hm := (partial_measurable hp hT ht I).complex_ofReal
  have hi := partial_integrable hf hd hs hS hT ht I
  unfold realPhaseFourier
  rw [phaseFourier_eq_fourier hm hi.ofReal,partial_euclidean,Helmholtz.fourier_sum _
    (f := fun i => field f i t) (fun i _ => (field_regular hp hT ht i).integrable)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (phaseFourier_eq_fourier (localized_smooth hp hT ht i).continuous.measurable.complex_ofReal
    (localized_mass hf hd hs hS hT ht i).1.ofReal p).symm

/-- Finite sums in the Hilbert-space model of the phase Sobolev space. -/
theorem partial_L2 (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (I : Finset ℕ) (ht : t ∈ Icc (0:ℝ) S) :
    phaseSobolevL2 (partial_sobolev hf hd hs hS hT I ht) =
    ∑ i ∈ I, phaseSobolevL2 (localized_sobolev hf hd hs hS hT i ht) := by
  let v := fun i => phaseSobolevL2 (localized_sobolev hf hd hs hS hT i ht)
  apply Lp.ext
  refine ((partial_sobolev hf hd hs hS hT I ht).weighted_memLp.coeFn_toLp).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum I v).symm
  have h (i : ℕ) : ∀ᵐ p ∂volume.prod volume,
      v i p = weightedTransform (sobolevIndex k) (localized f i t) p :=
    (localized_sobolev hf hd hs hS hT i ht).weighted_memLp.coeFn_toLp
  filter_upwards [ae_all_iff.mpr h] with p hp
  simp only [hp,weightedTransform,partial_transform hf hd hs hS hT I ht,Finset.smul_sum]

/-- Every finite sum is a continuous curve in the L² model of H^s*. -/
theorem partial_continuous (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (I : Finset ℕ) :
    Continuous (fun t : Icc (0:ℝ) S =>
      phaseSobolevL2 (partial_sobolev hf hd hs hS hT I t.property)) := by
  have heq : (fun t : Icc (0:ℝ) S =>
      phaseSobolevL2 (partial_sobolev hf hd hs hS hT I t.property)) =
      fun t => ∑ i ∈ I, phaseSobolevL2 (localized_sobolev hf hd hs hS hT i t.property) :=
    funext fun t => partial_L2 hf hd hs hS hT I t.property
  rw [heq]
  apply continuous_finsetSum
  intro i _
  obtain ⟨_,h⟩ := phaseContinuousOn_iff_continuous.mp (localized_continuous hf hd hs hS hT i)
  exact h

end BoltzmannSoft.VelocityPartition
