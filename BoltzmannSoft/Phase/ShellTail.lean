module

public import BoltzmannSoft.Phase.ShellSeries
public import BoltzmannSoft.Phase.Fatou

/-!
# Uniform estimates for the infinite tails

In §2.4 of Theorem 1 (`theo:main`), the partial sums reconstruct
the physical solution pointwise. Theorems `tail_transform_limit`
and `tail_bound` pass from this identity to a uniform H^s* estimate
for every tail. The use of nonnegativity in the domination by the
solution complements the allocation of A_R via (2.7), `eq:sup`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannSoft.Regular

namespace BoltzmannSoft.VelocityPartition

variable {k : Kernel} {d S t : ℝ} {f : Gas}

/-- The physical gas as a time-indexed family of phase densities. -/
def density (f : Gas) (t : ℝ) (z : Phase) : ℝ := f t z.1 z.2

/-- The part remaining after removing a finite collection of velocity pieces. -/
def tail (f : Gas) (I : Finset ℕ) (t : ℝ) : Phase → ℝ := density f t - partialSum f I t

/-- The empty partial sum leaves the full density. -/
theorem tail_empty (f : Gas) (t : ℝ) : tail f ∅ t = density f t := by
  funext z
  simp [tail,partialSum]

/-- Integrability of the full density follows directly from the
integrability of the characteristic supremum. -/
theorem density_integrable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) : Integrable (density f t) (volume.prod volume) := by
  have hi := (measurePreserving_flight_shear (-t)).integrable_comp_of_integrable
    (peak_integrable hf hd hs hS hT)
  have hm : Measurable (density f t) :=
    (physical_smooth (preFocus hf hd hs) hT ht).continuous.measurable
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hb := moving_le_peak hf ht (z.1 + (-t) • z.2,z.2)
  simp only [moving,neg_smul,← sub_eq_add_neg,sub_add_cancel] at hb
  rw [density,Real.norm_of_nonneg (hf.1.nonneg ..),Function.comp_apply,neg_smul,← sub_eq_add_neg]
  exact (le_mul_of_one_le_left (hf.1.nonneg ..) (one_le_pow₀ (one_le_bracket z.2) (n := 2))).trans hb

/-- The full density is square integrable by boundedness and positivity. -/
theorem density_memLp (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) : MemLp (density f t) 2 (volume.prod volume) := by
  have hi := density_integrable hf hd hs hS hT ht
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.mul_const (2*d)).mono' (hi.aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [density,Real.norm_of_nonneg (hf.1.nonneg ..)]
  exact hf.1.le_radius ..

/-- Pointwise reconstruction of the density, including all choices of
order of summation. -/
theorem localized_hasSum (f : Gas) (t : ℝ) (z : Phase) :
    HasSum (fun i => localized f i t z) (density f t z) := by
  simpa only [one_mul,density,localized] using (piece_hasSum z.2).mul_right (f t z.1 z.2)

/-- The nonnegative partial sums are all dominated by the same density. -/
theorem partial_le_density (hf : IsMildFixedPoint k d f)
    (I : Finset ℕ) (t : ℝ) (z : Phase) : ‖partialSum f I t z‖ ≤ density f t z := by
  have h (i : ℕ) : 0 ≤ localized f i t z :=
    mul_nonneg (piece_range _ _).1 (hf.1.nonneg ..)
  rw [partialSum,Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => h i))]
  exact sum_le_hasSum I (fun i _ => h i) (localized_hasSum f t z)

/-- Finite sums omitting a fixed set of radii converge pointwise to
the corresponding tail. -/
theorem partial_tendsto_tail (f : Gas) (I : Finset ℕ) (t : ℝ) (z : Phase) :
    Tendsto (fun J : Finset ℕ => partialSum f (J \ I) t z) atTop (𝓝 (tail f I t z)) := by
  have h : Tendsto (fun J => partialSum f J t z) atTop (𝓝 (density f t z)) :=
    localized_hasSum f t z
  apply (h.sub_const (partialSum f I t z)).congr'
  filter_upwards [eventually_ge_atTop I] with J hJ
  exact (Finset.sum_sdiff_eq_sub hJ).symm

/-- Fourier transforms of the finite tails converge at every frequency. -/
theorem tail_transform_limit (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (I : Finset ℕ) (ht : t ∈ Icc (0:ℝ) S) (p : Phase) :
    Tendsto (fun J : Finset ℕ => realPhaseFourier (partialSum f (J \ I) t) p)
      atTop (𝓝 (realPhaseFourier (tail f I t) p)) := by
  have hp := preFocus hf hd hs
  have hi := density_integrable hf hd hs hS hT ht
  have hm : Measurable (density f t) := (physical_smooth hp hT ht).continuous.measurable
  exact fourier_limit (F := fun J => partialSum f (J \ I) t)
    (fun J => partial_measurable hp hT ht _) (fun J => partial_integrable hf hd hs hS hT ht _)
    (hm.sub (partial_measurable hp hT ht I))
    (hi.sub (partial_integrable hf hd hs hS hT ht I)) hi
    (fun _ => partial_le_density hf _ t) (partial_tendsto_tail f I t) p

/-- The remaining mass budget after removal of a finite set of shells. -/
def remaining (f : Gas) (S : ℝ) (I : Finset ℕ) : ℝ :=
  (∑' n, mass f S n) - ∑ i ∈ I, mass f S i

/-- A finite sum over omitted indices is bounded by the full remaining budget. -/
theorem sum_sdiff_le_remaining (hf : IsMildFixedPoint k d f) (hS : 0 ≤ S) (ha : Summable (mass f S))
    (I J : Finset ℕ) : ∑ i ∈ J \ I, mass f S i ≤ remaining f S I := by
  have h : Disjoint (J \ I) I := Finset.disjoint_left.mpr fun _ hJ hI => (Finset.mem_sdiff.mp hJ).2 hI
  rw [remaining,le_sub_iff_add_le,← Finset.sum_union h]
  exact ha.sum_le_tsum _ fun i _ => mass_nonneg hf hS i

/-- The remaining budget tends to zero as finite subsets exhaust all radii. -/
theorem remaining_tendsto (ha : Summable (mass f S)) :
    Tendsto (remaining f S) atTop (𝓝 0) := by
  have h : Tendsto (fun I : Finset ℕ => ∑ i ∈ I, mass f S i)
      atTop (𝓝 (∑' n, mass f S n)) := ha.hasSum
  unfold remaining
  simpa only [sub_self] using h.const_sub (∑' n, mass f S n)

/-- The full tail has squared phase Sobolev norm bounded by the mass
budget still available, with a constant independent of time and of the
set of removed shells. -/
theorem tail_bound (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Finset ℕ, ∀ t ∈ Icc 0 S,
      IntegrablePhaseSobolev (sobolevIndex k) (tail f I t) ∧
      (∫ p, phaseWeight (sobolevIndex k) p * ‖realPhaseFourier (tail f I t) p‖ ^ 2
        ∂volume.prod volume) ≤ C * remaining f S I := by
  obtain ⟨C,hC,h⟩ := partial_bound hf hd hs hS hT
  have ha := mass_summable hf hd hs hS hT
  refine ⟨C,hC,fun I t ht => ?_⟩
  have hp := partial_sobolev hf hd hs hS hT I ht
  have hi : Integrable (tail f I t) (volume.prod volume) :=
    (density_integrable hf hd hs hS hT ht).sub hp.1
  have h₂ : MemLp (tail f I t) 2 (volume.prod volume) :=
    (density_memLp hf hd hs hS hT ht).sub hp.2.1
  have hM : 0 ≤ remaining f S I :=
    sub_nonneg.mpr (ha.sum_le_tsum _ fun i _ => mass_nonneg hf hS i)
  obtain ⟨he,hb⟩ := energy_limit (F := fun J => partialSum f (J \ I) t)
    (mul_nonneg hC.le hM) (fun J => (h (J \ I) t ht).1)
    (fun J => (h (J \ I) t ht).2.trans
      (mul_le_mul_of_nonneg_left (sum_sdiff_le_remaining hf hS ha I J) hC.le)) hi
    (tail_transform_limit hf hd hs hS hT I ht)
  exact ⟨⟨hi,h₂,he⟩,hb⟩

/-- Critical Sobolev membership for every full slice by the tail
estimate applied to the empty set of removed radii. -/
theorem density_sobolev (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) : IntegrablePhaseSobolev (sobolevIndex k) (density f t) := by
  obtain ⟨_,_,h⟩ := tail_bound hf hd hs hS hT
  rw [← tail_empty]
  exact (h ∅ t ht).1

end BoltzmannSoft.VelocityPartition
