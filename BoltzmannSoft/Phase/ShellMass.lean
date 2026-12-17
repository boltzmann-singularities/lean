module

public import BoltzmannSoft.Phase.Partition
public import BoltzmannSoft.Conservation.Limit
public import BoltzmannSoft.Mild.Continuity

/-!
# Summable mass on velocity shells

For the endpoint estimate of Theorem 1 (`theo:main`, §2.4), define A_R
using the actual supremum on the compact initial slab and the shells
from `VelocityPartition.piece`. The majorant from (2.7), `eq:sup`,
and the overlap of three give `mass_summable`. Returning to physical
coordinates gives the L¹ estimate `localized_mass` with constant four.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannSoft.Regular

namespace BoltzmannSoft.VelocityPartition

/-- The velocity localisation h_R = ψ_R f in physical variables. -/
def localized (f : Gas) (n : ℕ) (t : ℝ) (z : Phase) : ℝ :=
  piece n z.2 * f t z.1 z.2

/-- Energy weight times the supremum along the initial characteristic. -/
def peak (f : Gas) (S : ℝ) (z : Phase) : ℝ :=
  bracket z.2 ^ 2 * ⨆ t : Icc (0 : ℝ) S, moving f t z

/-- The integrand for A_R in characteristic coordinates. -/
def peakShell (f : Gas) (S : ℝ) (n : ℕ) : Phase → ℝ :=
  (Prod.snd ⁻¹' shell n).indicator (peak f S)

/-- The coefficient A_R in §2.4, at radius R = 2ⁿ. -/
def mass (f : Gas) (S : ℝ) (n : ℕ) : ℝ :=
  ∫ z, peakShell f S n z ∂volume.prod volume

variable {k : Kernel} {d S t : ℝ} {f : Gas}

private theorem peak_bdd (hf : IsMildFixedPoint k d f) (S : ℝ) (z : Phase) :
    BddAbove (range (fun t : Icc (0:ℝ) S => moving f t z)) :=
  ⟨2*d,forall_mem_range.mpr fun t => hf.1.le_radius t _ _⟩

/-- The supremum controls the moving energy pointwise. -/
theorem moving_le_peak (hf : IsMildFixedPoint k d f) (ht : t ∈ Icc (0:ℝ) S) (z : Phase) :
    bracket z.2 ^ 2 * moving f t z ≤ peak f S z :=
  mul_le_mul_of_nonneg_left (le_ciSup (peak_bdd hf S z) ⟨t,ht⟩) (sq_nonneg _)

/-- The application of (2.7) uses nonnegativity on every characteristic. -/
theorem peak_nonneg (hf : IsMildFixedPoint k d f) (hS : 0 ≤ S) (z : Phase) :
    0 ≤ peak f S z := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) S := ⟨le_rfl,hS⟩
  exact (mul_nonneg (sq_nonneg _) (hf.1.nonneg _ _ _)).trans (moving_le_peak hf ht z)

/-- Integrability of the supremum in the definition of A_R, before
restriction to a shell. -/
theorem peak_integrable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    Integrable (peak f S) (volume.prod volume) := by
  have : Nonempty (Icc (0:ℝ) S) := ⟨⟨0,le_rfl,hS⟩⟩
  have hc (t : Icc (0:ℝ) S) : Continuous (moving f t) :=
    (hf.continuousOn hd hs).comp_continuous
      (show Continuous (fun z : Phase => ((t:ℝ), z.1 + (t:ℝ) • z.2, z.2)) by fun_prop)
      (fun _ => ⟨t.property.1,t.property.2.trans (by linarith)⟩)
  have hm : Measurable (fun z => ⨆ t : Icc (0:ℝ) S, moving f t z) :=
    (lowerSemicontinuous_ciSup (f := fun t : Icc (0:ℝ) S => moving f t) (peak_bdd hf S)
      (fun t => (hc t).lowerSemicontinuous)).measurable
  have hmp : Measurable (peak f S) :=
    ((bracket_contDiff.continuous.measurable.comp measurable_snd).pow_const (2:ℕ)).mul hm
  obtain ⟨A,hA,h⟩ := hf.supremum_majorant hd hs
  refine hA.mono' hmp.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (peak_nonneg hf hS z), peak,
    Real.mul_iSup_of_nonneg (sq_nonneg _)]
  apply ciSup_le
  intro t
  refine le_trans ?_ (h z t ⟨t.property.1,t.property.2.trans hT.le⟩)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hf.1.nonneg ..)

/-- Integrability on every shell. -/
theorem peakShell_integrable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) (n : ℕ) :
    Integrable (peakShell f S n) (volume.prod volume) :=
  (peak_integrable hf hd hs hS hT).indicator ((shell_closed n).measurableSet.preimage measurable_snd)

/-- Nonnegativity of A_R. -/
theorem mass_nonneg (hf : IsMildFixedPoint k d f) (hS : 0 ≤ S) (n : ℕ) :
    0 ≤ mass f S n :=
  integral_nonneg (indicator_nonneg fun z _ => peak_nonneg hf hS z)

/-- Every finite sum of shell indicators is bounded by three. -/
theorem shell_sum_le (s : Finset ℕ) (v : Vel) (a : ℝ) (ha : 0 ≤ a) :
    (∑ n ∈ s, (shell n).indicator (fun _ => a) v) ≤ 3*a := by
  classical
  let t := s.filter fun n => v ∈ shell n
  have h : t.card ≤ 3 := overlap fun n hn => (Finset.mem_filter.mp hn).2
  have he : (∑ n ∈ s, (shell n).indicator (fun _ => a) v) = ∑ _n ∈ t, a := by
    unfold t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : v ∈ shell n <;> simp [hn]
  rw [he, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) ha

/-- The sum of A_R over all dyadic radii is finite. -/
theorem mass_summable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    Summable (mass f S) := by
  have hi := peak_integrable hf hd hs hS hT
  have hn := peakShell_integrable hf hd hs hS hT
  refine summable_of_sum_le (c := ∫ z, 3 * peak f S z ∂volume.prod volume)
    (mass_nonneg hf hS) fun s => ?_
  unfold mass
  rw [← integral_finsetSum s (f := peakShell f S) (fun n _ => hn n)]
  apply integral_mono (integrable_finsetSum s (fun n _ => hn n)) (hi.const_mul 3)
  intro z
  refine le_trans ?_ (shell_sum_le s z.2 (peak f S z) (peak_nonneg hf hS z))
  apply le_of_eq
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hv : z.2 ∈ shell n <;> simp [peakShell, hv]

/-- Outside the shell the spatially unrestricted piece vanishes. -/
theorem localized_zero (f : Gas) (n : ℕ) (t : ℝ) {z : Phase} (hz : z.2 ∉ shell n) :
    localized f n t z = 0 := by
  have h : piece n z.2 = 0 := by
    by_contra h
    exact hz (piece_support n (subset_closure h))
  rw [localized, h, zero_mul]

/-- After pulling back by free flight, the spatial density is controlled
by the supremum divided by R². -/
theorem localized_point (hf : IsMildFixedPoint k d f) (ht : t ∈ Icc (0:ℝ) S)
    (n : ℕ) (z : Phase) :
    ‖localized f n t (z.1 + t • z.2,z.2)‖ ≤ (4 / R n ^ 2) * peakShell f S n z := by
  have hr := R_pos n
  by_cases hz : z.2 ∈ shell n
  · rw [peakShell, indicator_of_mem (show z ∈ Prod.snd ⁻¹' shell n from hz)]
    have hF : 0 ≤ moving f t z := hf.1.nonneg ..
    change ‖piece n z.2 * moving f t z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (piece_range n _).1 hF)]
    refine (mul_le_of_le_one_left hF (piece_range n _).2).trans ?_
    have hv := pow_le_pow_left₀ hr.le hz.1 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [moving_le_peak hf ht z,mul_le_mul_of_nonneg_right hv hF]
  · rw [localized_zero f n t (z := (z.1 + t • z.2,z.2)) hz, norm_zero, peakShell,
      indicator_of_notMem (show z ∉ Prod.snd ⁻¹' shell n from hz), mul_zero]

/-- The L¹ norm of the physical piece h_R is bounded by 4 A_R R⁻²,
uniformly for all times in the chosen slab. -/
theorem localized_mass (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n : ℕ) :
    Integrable (localized f n t) (volume.prod volume) ∧
    (∫ z, ‖localized f n t z‖ ∂volume.prod volume) ≤ 4 / R n ^ 2 * mass f S n := by
  let A := fun z => 4 / R n ^ 2 * peakShell f S n z
  have hi : Integrable A (volume.prod volume) :=
    (peakShell_integrable hf hd hs hS hT n).const_mul _
  have hc : Continuous (fun z : Phase => f t z.1 z.2) :=
    (hf.continuousOn hd hs).comp_continuous
      (show Continuous (fun z : Phase => (t,z.1,z.2)) by fun_prop)
      (fun _ => ⟨ht.1,ht.2.trans (by linarith)⟩)
  have hm : Continuous (localized f n t) := ((piece_smooth n).continuous.comp continuous_snd).mul hc
  have ha := (measurePreserving_flight_shear (-t)).integrable_comp_of_integrable hi
  have hh (z : Phase) : ‖localized f n t z‖ ≤ A (z.1 + (-t) • z.2,z.2) := by
    simpa only [neg_smul, ← sub_eq_add_neg, sub_add_cancel] using
      localized_point hf ht n (z.1 + (-t) • z.2,z.2)
  have hj : Integrable (localized f n t) (volume.prod volume) :=
    ha.mono' hm.aestronglyMeasurable (Eventually.of_forall hh)
  refine ⟨hj, (integral_mono hj.norm ha hh).trans_eq ?_⟩
  exact (integral_flight_shear (-t) A).trans (integral_const_mul _ _)

end BoltzmannSoft.VelocityPartition
