module

public import BoltzmannSoft.Comparison.Integral
public import BoltzmannSoft.Comparison.Representative

/-!
# The comparison principle with a time-dependent frequency bound

In Theorem 1 (`theo:main`, §2.3), the competitor preserves only mass.
The Grönwall estimate for (1.1), `eq:be`, closes on any compact slab
with an integrable frequency bound. We also recover a single exceptional
set of free lines for the whole slab, using continuity of their traces.

Main declarations `comparison_unique` and
`ConservativeMildOn.agree_on_lines`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft

open Comparison

variable {k : Kernel} {R d T : ℝ} {f g : Gas} {B : ℝ → ℝ}

/-- Conservation of mass gives all the moment information used in comparison. -/
theorem ConservativeMildOn.comparisonData (hf : ConservativeMildOn k d T f) :
    ComparisonData k d T f := by
  refine ⟨hf.borel, hf.nonneg, ?_, ?_, hf.lines.mono fun _ h => h.comparisonLine⟩
  · intro s hs
    simpa only [one_mul] using (hf.conserved s hs).1.1
  · intro s hs
    simpa only [one_mul] using (hf.conserved s hs).1.2

/-- Comparison for Borel representatives with equal total mass. Only
the first gas has to belong to the ball. -/
theorem comparison_unique {data : Vel → Vel → ℝ} {M : ℝ}
    (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (hB : FrequencyBound k R T B) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) := by
  have hi := finite_gap hf hg le_rfl
  have hn (s : ℝ) : 0 ≤ slice (gap f g) s := fun _ => gap_nonneg f g s _ _
  have hj : IntegrableOn (fun s => 2 * B s * total (gap f g) s) (Icc 0 T) := by
    simp only [mul_assoc]
    exact (hi.product (gap_measurable hf.borel hg.borel)
      (fun s _ => gap_nonneg f g s) hB le_rfl).integrable.const_mul _
  have hz := comparison_gronwall_integrable (B := fun s => 2 * B s) (A := total (gap f g))
    (hB.integrable.integrable.const_mul _) hj (fun s hs => mul_nonneg zero_le_two (hB.nonneg s hs))
    (fun s _ => integral_nonneg (hn s)) (fun _ hs => gap_bound hf hg hball hs hB)
  intro s hs
  have h0 := (integral_eq_zero_iff_of_nonneg (hn s) (hi.integrable s hs)).mp (hz s hs)
  filter_upwards [h0] with z he
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

/-- Continuous line restrictions and agreement on every phase slice imply
agreement on almost every whole characteristic. -/
theorem MassMildOn.agree_of_slices (hf : MassMildOn k d T f) (hg : MassMildOn k d T g)
    (hT : 0 ≤ T)
    (he : ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2)) :
    AgreeOnLines T f g := by
  let c := fun t : ℝ => max 0 (min t T)
  have hc (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hq : ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ q : ℚ,
      f (c q) (z.1 + c q • z.2) z.2 = g (c q) (z.1 + c q • z.2) z.2 :=
    ae_all_iff.mpr fun q => (measurePreserving_flight_shear (c q)).quasiMeasurePreserving.ae
      (he (c q) (hc q))
  filter_upwards [hf.lines,hg.lines,hq] with z hz hz' heq t ht
  have hc' : c t = t := by unfold c; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hcf := hz.continuousOn.comp_continuous (show Continuous c by unfold c; fun_prop) hc
  have hcg := hz'.continuousOn.comp_continuous (show Continuous c by unfold c; fun_prop) hc
  obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have H := tendsto_nhds_unique_of_eventuallyEq ((hcf.tendsto t).comp hu)
    ((hcg.tendsto t).comp hu) (Eventually.of_forall fun n => heq (u n))
  simpa only [Function.comp_apply, hc'] using H

/-- Uniqueness on almost all complete free lines across the slab, with
no joint measurability assumption or energy requirement on the competitor. -/
theorem ConservativeMildOn.agree_on_lines (hf : ConservativeMildOn k d T f)
    (hball : GasBall k R f) (hB : FrequencyBound k R T B) (hg : MassMildOn k d T g) :
    AgreeOnLines T f g := by
  by_cases hT : 0 ≤ T
  · obtain ⟨g',hg',he⟩ := hg.representative hT
    refine hf.massMildOn.agree_of_slices hg hT fun s hs => ?_
    exact (comparison_unique hf.comparisonData hg' hball hB s hs).trans (he.slice hs).symm
  · exact Eventually.of_forall fun _ _ hs => (hT (hs.1.trans hs.2)).elim

end BoltzmannSoft
