module

public import BoltzmannBlowup.Comparison.Integral
public import BoltzmannBlowup.Conservation.Weighted
public import BoltzmannBlowup.Mild.Characteristic

/-!
# Uniqueness before focusing

This module proves the uniqueness assertion of Theorem 1
(`theo:main`, §2.4), including arbitrary nonnegative conservative mild
competitors with the datum (1.2). We prove equality almost everywhere
in phase space at each fixed time before the focus and hence equality
almost everywhere in space-time. Only the distinguished solution
needs the upper envelope. The comparison does not use regularity of
either gas.

Main declarations `comparison_unique_of_conservative`, `unique_before_focus_slice` and
`unique_before_focus`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup

open Comparison

variable {k : Kernel} {R d t T : ℝ} {f g : Gas}

/-- The conservative class supplies all the inputs of the comparison. -/
theorem ConservativeMildOn.comparisonData (hf : ConservativeMildOn k d T f) (hd : 0 < d) :
    ComparisonData k d T f :=
  ⟨hf.borel, hf.nonneg, fun s hs => ((hf.conserved s hs).weighted hd).1,
    fun s hs => ((hf.conserved s hs).weighted hd).2,
    hf.lines.mono fun _ h => h.comparisonLine⟩

/-- Restrict a conservative mild solution to an earlier compact slab. -/
theorem ConservativeMildOn.mono (hf : ConservativeMildOn k d T f) (ht : t ≤ T) :
    ConservativeMildOn k d t f := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  refine ⟨hf.borel, fun s hs => hf.nonneg s (hsub hs),
    fun s hs => hf.conserved s (hsub hs), ?_⟩
  filter_upwards [hf.lines] with z hz
  exact ⟨ae_restrict_of_ae_restrict_of_subset hsub hz.velocity, hz.gain_time.mono_set hsub,
    hz.loss_time.mono_set hsub, fun s hs => hz.equation s (hsub hs)⟩

/-- Conservation for a fixed point places it in the mild class used
for comparison and, for `T = 2`, for the continuation in Theorem 1. -/
theorem conservativeMildOn_of_fixedPoint (hf : IsMildFixedPoint k d f)
    (hT : T ≤ 2) (hc : ∀ s ∈ Icc 0 T, Conserved k d f s) :
    ConservativeMildOn k d T f :=
  ⟨hf.1.1, fun s _ => hf.1.nonneg s, hc, Eventually.of_forall (hf.characteristic hT)⟩

/-- Uniqueness on each compact pre-focus slab assuming only the combined
mass-energy conservation law. Any common initial datum is allowed. Grönwall applies to the absolute
discrepancy, since its weighted integral is twice the integral of the
positive part. -/
theorem comparison_unique {data : Vel → Vel → ℝ} {M : ℝ}
    (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (hT : T < 1) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) := by
  have hi := finite_gap hf hg le_rfl
  have hn (s : ℝ) : 0 ≤ weighted (gap f g) s :=
    fun z => weighted_nonneg (gap_nonneg f g s) z
  have hz := comparison_gronwall_integrable hi.time
    (mul_nonneg zero_le_two (coefficient_nonneg hball.radius_nonneg T))
    (fun s _ => integral_nonneg (hn s)) (fun _ hs => gap_bound hf hg hball hs hT)
  intro s hs
  have h0 := (integral_eq_zero_iff_of_nonneg (hn s) (hi.slice s hs)).mp (hz s hs)
  filter_upwards [h0] with z he
  change bracket z.2 ^ 2 * |f s z.1 z.2 - g s z.1 z.2| = 0 at he
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (weight_pos z.2).ne'))

/-- Agreement with any conservative mild competitor on a compact slab
before the focus. There is no envelope bound on the competitor. -/
theorem comparison_unique_of_conservative (hd : 0 < d)
    (hf : ConservativeMildOn k d T f) (hg : ConservativeMildOn k d T g)
    (hball : GasBall k R f) (hT : T < 1) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) :=
  comparison_unique (hf.comparisonData hd) (hg.comparisonData hd) hball hT

/-- The pre-focus class from §1.2. Local time integrability and the
integrated equation are required on every compact subinterval starting
at zero. -/
def ConservativeMildBefore (k : Kernel) (d : ℝ) (g : Gas) : Prop :=
  ∀ T ∈ Ico (0 : ℝ) 1, ConservativeMildOn k d T g

/-- At every time before focusing the conserved mild competitor agrees
almost everywhere on the phase slice. -/
theorem unique_before_focus_slice (hd : 0 < d)
    (hf : ConservativeMildOn k d 2 f) (hball : GasBall k R f)
    (hg : ConservativeMildBefore k d g) (ht : t ∈ Ico (0 : ℝ) 1) :
    (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) :=
  comparison_unique_of_conservative hd (hf.mono (ht.2.le.trans (by norm_num)))
    (hg t ht) hball ht.2 t ⟨ht.1, le_rfl⟩

/-- The uniqueness assertion in Theorem 1, with the product of Lebesgue
time measure restricted to `[0,1)` and Lebesgue phase measure. -/
theorem unique_before_focus (hd : 0 < d)
    (hf : ConservativeMildOn k d 2 f) (hball : GasBall k R f)
    (hg : ConservativeMildBefore k d g) :
    (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
      =ᵐ[(volume.restrict (Ico 0 1)).prod (volume.prod volume)]
        (fun z => g z.1 z.2.1 z.2.2) := by
  have hg' : BorelGas g := (hg 0 ⟨le_rfl, zero_lt_one⟩).borel
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.borel hg')).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  exact unique_before_focus_slice hd hf hball hg hs

end BoltzmannBlowup
