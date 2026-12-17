module

public import BoltzmannSoft.Comparison.Balance

/-!
# The mass comparison inequality in §2.3

Two mass-preserving mild solutions of (1.1), `eq:be`, with the same datum
have equal mass. Hence the integral of the absolute discrepancy is
twice the integral of the positive part. We use this identity and
cancel two diagonal operators to obtain the integral inequality in
the uniqueness proof of Theorem 1 (`theo:main`).

Main declarations `total_gap_eq`, `positiveMass_comparison` and `gap_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Comparison

variable {k : Kernel} {R M t T : ℝ} {data : Vel → Vel → ℝ} {f g h : Gas} {B : ℝ → ℝ}

private theorem finite_slab (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (ht : t ≤ T) (hb : BorelGas h)
    (hn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ h s x v)
    (hle : ∀ s ∈ Icc 0 T, ∀ x v, h s x v ≤ f s x v + g s x v) : FiniteSlab h t (M + M) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have hslice (s : ℝ) (hs : s ∈ Icc 0 T) :
      Integrable (slice h s) (volume.prod volume) ∧ total h s ≤ M + M := by
    have hF : Integrable (slice f s) (volume.prod volume) := hf.moment s hs
    have hG : Integrable (slice g s) (volume.prod volume) := hg.moment s hs
    have hw (z : Vel × Vel) : slice h s z ≤ (slice f s + slice g s) z := hle s hs _ _
    have hI := (hF.add hG).mono' (slice_measurable hb s).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (show 0 ≤ slice h s z from hn s hs _ _)]
        exact hw z)
    refine ⟨hI, (integral_mono hI (hF.add hG) hw).trans_eq ?_⟩
    rw [integral_add' hF hG]
    exact congrArg₂ (· + ·) (hf.conserved s hs) (hg.conserved s hs)
  exact ⟨fun s hs => (hslice s (hsub hs)).1,fun s hs => (hslice s (hsub hs)).2⟩

/-- The absolute discrepancy is bounded in mass by twice the common mass. -/
theorem finite_gap (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (ht : t ≤ T) : FiniteSlab (gap f g) t (M + M) := by
  refine finite_slab hf hg ht (gap_measurable hf.borel hg.borel)
    (fun s _ => gap_nonneg f g s) ?_
  intro s hs x v
  unfold gap
  exact abs_sub_le_iff.mpr ⟨by linarith only [hg.nonneg s hs x v],
    by linarith only [hf.nonneg s hs x v]⟩

/-- The signed error bound is integrable after the shear. The two
diagonal collision terms cancel, leaving only the mixed loss term. -/
theorem majorant_cancellation (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (ht : t ≤ T) (hB : FrequencyBound k R T B) :
    Integrable (transported (majorant k f g)) (slab t) ∧
    (∫ p, transported (majorant k f g) p ∂slab t) =
      (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ∧
    (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ≤
      ∫ s in Icc 0 t, B s * total (gap f g) s := by
  have hm := shared_ball hball hg.borel
  have hfi := finite_slab hf hg ht hf.borel hf.nonneg fun s hs x v =>
    le_add_of_nonneg_right (hg.nonneg s hs x v)
  have hmi := finite_slab hf hg ht hm.1 (fun s _ => hm.nonneg s) fun s hs x v =>
    (min_le_left _ _).trans (le_add_of_nonneg_right (hg.nonneg s hs x v))
  obtain ⟨hF, hF'⟩ := diagonal_cancellation hball hfi hB ht
  obtain ⟨hM, hM'⟩ := diagonal_cancellation hm hmi hB ht
  obtain ⟨hL, hL'⟩ := residual_bound hm (gap_measurable hf.borel hg.borel)
    (fun s _ => gap_nonneg f g s) (finite_gap hf hg ht) ht hB
  have he : transported (majorant k f g) =
      transported (collisionRhs k f) - transported (collisionRhs k (shared f g)) +
      transported (sink k (shared f g) (gap f g)) := rfl
  rw [he]
  refine ⟨(hF.sub hM).add hL, ?_⟩
  rw [integral_add' (hF.sub hM) hL, integral_sub' hF hM, hF', hM', sub_zero, zero_add]
  exact ⟨transported_integral hL, (transported_integral hL).symm.le.trans hL'⟩

/-- Integrated bound on the signed comparison expression in §2.3. -/
theorem majorant_bound (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (ht : t ≤ T) (hB : FrequencyBound k R T B) :
    Integrable (transported (majorant k f g)) (slab t) ∧
    (∫ p, transported (majorant k f g) p ∂slab t) ≤
      ∫ s in Icc 0 t, B s * total (gap f g) s := by
  obtain ⟨hi, he, hb⟩ := majorant_cancellation hf hg hball ht hB
  exact ⟨hi, he.le.trans hb⟩

private theorem slice_gap_eq (f g : Gas) (t : ℝ) (z : Vel × Vel) :
    slice (gap f g) t z = 2 * max (slice f t z - slice g t z) 0 -
      (slice f t z - slice g t z) := by
  unfold slice gap
  rcases le_total 0 (f t z.1 z.2 - g t z.1 z.2) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

/-- Conservation of mass identifies the integral of the
absolute discrepancy with twice the integral of the positive part.
Both are global phase integrals, with no equality required at fixed
position. -/
theorem total_gap_eq (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (ht : t ∈ Icc 0 T) :
    total (gap f g) t =
      2 * ∫ z : Vel × Vel, max (transported f (t,z) - transported g (t,z)) 0
          ∂volume.prod volume := by
  have hF : Integrable (slice f t) (volume.prod volume) := hf.moment t ht
  have hG : Integrable (slice g t) (volume.prod volume) := hg.moment t ht
  have he : total f t = total g t := (hf.conserved t ht).trans (hg.conserved t ht).symm
  let P := fun z : Vel × Vel => max (slice f t z - slice g t z) 0
  have hP : Integrable P (volume.prod volume) := (hF.sub hG).pos_part
  have hD : Integrable (fun z => slice f t z - slice g t z) (volume.prod volume) := hF.sub hG
  have heq : slice (gap f g) t = fun z =>
      2 * P z - (slice f t z - slice g t z) := funext (slice_gap_eq f g t)
  have hs : (∫ z : Vel × Vel, max (transported f (t,z) - transported g (t,z)) 0
      ∂volume.prod volume) = ∫ z, P z ∂volume.prod volume := integral_flight_shear t P
  unfold total at he ⊢
  rw [hs, heq, integral_sub (hP.const_mul 2) hD, integral_const_mul,
    integral_sub hF hG, he, sub_self, sub_zero]

/-- The phase integral of the positive part, pulled
back to the initial line labels by the free shear. -/
def positiveMass (f g : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, max (transported f (t,z) - transported g (t,z)) 0 ∂volume.prod volume

/-- Integrating the one-sided bound on free lines controls the
positive part before cancellation of the diagonal terms. -/
theorem positiveMass_le_majorant (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) (ht : t ∈ Icc 0 T)
    (hi : Integrable (transported (majorant k f g)) (slab t)) :
    positiveMass f g t ≤ ∫ p, transported (majorant k f g) p ∂slab t := by
  rw [integral_prod_symm _ hi]
  have hF : Integrable (fun z : Vel × Vel => transported f (t,z)) (volume.prod volume) :=
    (measurePreserving_flight_shear t).integrable_comp_of_integrable (hf.moment t ht)
  have hG : Integrable (fun z : Vel × Vel => transported g (t,z)) (volume.prod volume) :=
    (measurePreserving_flight_shear t).integrable_comp_of_integrable (hg.moment t ht)
  refine integral_mono_ae (hF.sub hG).pos_part hi.integral_prod_right ?_
  filter_upwards [hf.lines, hg.lines, hi.prod_left_ae] with z hfz hgz hz
  exact line_comparison hf hg hfz hgz ht hz

/-- Both inequalities of the integrated comparison in §2.3, including
the intermediate loss with the common part as its coefficient. -/
theorem positiveMass_comparison (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) (hball : GasBall k R f) (ht : t ∈ Icc 0 T)
    (hB : FrequencyBound k R T B) :
    positiveMass f g t ≤ (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ∧
    (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ≤
      ∫ s in Icc 0 t, 2 * B s * positiveMass f g s := by
  obtain ⟨hi, he, hb⟩ := majorant_cancellation hf hg hball ht.2 hB
  refine ⟨?_, hb.trans_eq ?_⟩
  · exact (positiveMass_le_majorant hf hg ht hi).trans_eq he
  · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [total_gap_eq hf hg ⟨hs.1,hs.2.trans ht.2⟩]
    unfold positiveMass
    ring

/-- The comparison inequality in §2.3, integrated over all phase
space and stated directly for the absolute discrepancy. The time-dependent
coefficient need only be integrable, even across time one. -/
theorem gap_bound (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (ht : t ∈ Icc 0 T) (hB : FrequencyBound k R T B) :
    total (gap f g) t ≤ ∫ s in Icc 0 t, 2 * B s * total (gap f g) s := by
  obtain ⟨hi,hb⟩ := majorant_bound hf hg hball ht.2 hB
  rw [total_gap_eq hf hg ht]
  refine (mul_le_mul_of_nonneg_left ((positiveMass_le_majorant hf hg ht hi).trans hb)
    zero_le_two).trans_eq ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ => (mul_assoc _ _ _).symm

end BoltzmannSoft.Comparison
