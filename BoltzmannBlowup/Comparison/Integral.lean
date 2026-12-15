module

public import BoltzmannBlowup.Comparison.Balance

/-!
# The weighted integral inequality in §2.4

Two gases in the class of conservative mild solutions of Theorem 1
(`theo:main`) have equal combined mass and energy. Hence the full
absolute discrepancy has twice the integral of the positive part.
`gap_bound` combines this fact with the estimate on characteristics
and cancellation of the two diagonal collision operators.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Comparison

variable {k : Kernel} {R M t T : ℝ} {data : Vel → Vel → ℝ} {f g h : Gas}

private theorem finite_slab (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (ht : t ≤ T) (hb : BorelGas h)
    (hn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ h s x v)
    (hle : ∀ s ∈ Icc 0 T, ∀ x v, h s x v ≤ f s x v + g s x v) : FiniteSlab h t := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have hslice (s : ℝ) (hs : s ∈ Icc 0 T) :
      Integrable (weighted h s) (volume.prod volume) ∧ total h s ≤ M + M := by
    have hF : Integrable (weighted f s) (volume.prod volume) := hf.moment s hs
    have hG : Integrable (weighted g s) (volume.prod volume) := hg.moment s hs
    have hw (z : Vel × Vel) : weighted h s z ≤ (weighted f s + weighted g s) z := by
      simp only [Pi.add_apply, weighted, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hle s hs _ _) (sq_nonneg _)
    have hI := (hF.add hG).mono' (weighted_slice hb s).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg (hn s hs) z)]
        exact hw z)
    refine ⟨hI, (integral_mono hI (hF.add hG) hw).trans_eq ?_⟩
    rw [integral_add' hF hG]
    exact congrArg₂ (· + ·) (hf.conserved s hs) (hg.conserved s hs)
  refine ⟨fun s hs => (hslice s (hsub hs)).1, ?_⟩
  have hm : IntegrableOn (fun _ : ℝ => M + M) (Icc 0 t) := integrableOn_const measure_Icc_lt_top.ne
  refine hm.integrable.mono' (total_measurable hb).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hn' : 0 ≤ total h s := integral_nonneg fun z => weighted_nonneg (hn s (hsub hs)) z
  rw [Real.norm_eq_abs, abs_of_nonneg hn']
  exact (hslice s (hsub hs)).2

/-- The absolute discrepancy has finite weighted mass at every time,
with an integrable bound on its phase integral. -/
theorem finite_gap (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (ht : t ≤ T) : FiniteSlab (gap f g) t := by
  refine finite_slab hf hg ht (gap_measurable hf.borel hg.borel)
    (fun s _ => gap_nonneg f g s) ?_
  intro s hs x v
  unfold gap
  exact abs_sub_le_iff.mpr ⟨by linarith only [hg.nonneg s hs x v],
    by linarith only [hf.nonneg s hs x v]⟩

/-- The signed error bound is integrable after the shear. The two
diagonal collision terms cancel, leaving only the mixed loss term. -/
theorem majorant_cancellation (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (ht : t ≤ T) (hT : T < 1) :
    Integrable (transported (majorant k f g)) (slab t) ∧
    (∫ p, transported (majorant k f g) p ∂slab t) =
      (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ∧
    (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ≤
      coefficient R T * ∫ s in Icc 0 t, total (gap f g) s := by
  have hm := shared_ball hball hg.borel
  have hfi := finite_slab hf hg ht hf.borel hf.nonneg fun s hs x v =>
    le_add_of_nonneg_right (hg.nonneg s hs x v)
  have hmi := finite_slab hf hg ht hm.1 (fun s _ => hm.nonneg s) fun s hs x v =>
    (min_le_left _ _).trans (le_add_of_nonneg_right (hg.nonneg s hs x v))
  obtain ⟨hF, hF'⟩ := diagonal_cancellation hball hfi (ht.trans_lt hT)
  obtain ⟨hM, hM'⟩ := diagonal_cancellation hm hmi (ht.trans_lt hT)
  obtain ⟨hL, hL'⟩ := residual_bound hm (gap_measurable hf.borel hg.borel)
    (fun s _ => gap_nonneg f g s) (finite_gap hf hg ht) ht hT
  have he : transported (majorant k f g) =
      transported (collisionRhs k f) - transported (collisionRhs k (shared f g)) +
      transported (sink k (shared f g) (gap f g)) := by
    funext p
    simp only [Pi.sub_apply, Pi.add_apply, transported, weighted, majorant, mul_sub, mul_add]
  rw [he]
  refine ⟨(hF.sub hM).add hL, ?_⟩
  rw [integral_add' (hF.sub hM) hL, integral_sub' hF hM, hF', hM', sub_zero, zero_add]
  exact ⟨transported_integral hL, (transported_integral hL).symm.le.trans hL'⟩

/-- Integrated bound on the signed comparison expression in §2.4. -/
theorem majorant_bound (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (ht : t ≤ T) (hT : T < 1) :
    Integrable (transported (majorant k f g)) (slab t) ∧
    (∫ p, transported (majorant k f g) p ∂slab t) ≤
      coefficient R T * ∫ s in Icc 0 t, total (gap f g) s := by
  obtain ⟨hi, he, hb⟩ := majorant_cancellation hf hg hball ht hT
  exact ⟨hi, he.le.trans hb⟩

private theorem weighted_gap_eq (f g : Gas) (t : ℝ) (z : Vel × Vel) :
    weighted (gap f g) t z = 2 * max (weighted f t z - weighted g t z) 0 -
      (weighted f t z - weighted g t z) := by
  unfold weighted gap
  rw [← mul_sub]
  rcases le_total 0 (f t z.1 z.2 - g t z.1 z.2) with h | h
  · rw [abs_of_nonneg h, max_eq_left (mul_nonneg (sq_nonneg _) h)]
    ring
  · rw [abs_of_nonpos h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)]
    ring

/-- Conservation of mass and energy identifies the integral of the
absolute discrepancy with twice the integral of the positive part.
Both are global phase integrals, with no equality required at fixed
position. -/
theorem total_gap_eq (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (ht : t ∈ Icc 0 T) :
    total (gap f g) t =
      2 * ∫ z : Vel × Vel, max (transported f (t,z) - transported g (t,z)) 0
          ∂volume.prod volume := by
  have hF : Integrable (weighted f t) (volume.prod volume) := hf.moment t ht
  have hG : Integrable (weighted g t) (volume.prod volume) := hg.moment t ht
  have he : total f t = total g t := (hf.conserved t ht).trans (hg.conserved t ht).symm
  let P := fun z : Vel × Vel => max (weighted f t z - weighted g t z) 0
  have hP : Integrable P (volume.prod volume) := (hF.sub hG).pos_part
  have hD : Integrable (fun z => weighted f t z - weighted g t z) (volume.prod volume) := hF.sub hG
  have heq : weighted (gap f g) t = fun z =>
      2 * P z - (weighted f t z - weighted g t z) := funext (weighted_gap_eq f g t)
  have hs : (∫ z : Vel × Vel, max (transported f (t,z) - transported g (t,z)) 0
      ∂volume.prod volume) = ∫ z, P z ∂volume.prod volume := integral_flight_shear t P
  unfold total at he ⊢
  rw [hs, heq, integral_sub (hP.const_mul 2) hD, integral_const_mul,
    integral_sub hF hG, he, sub_self, sub_zero]

/-- The velocity-weighted phase integral of the positive part, pulled
back to the initial line labels by the free shear. -/
def positiveMass (f g : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, max (transported f (t,z) - transported g (t,z)) 0 ∂volume.prod volume

/-- The two parts in §2.4 have equal weighted mass, so the positive
part is integrable in time on the whole slab. -/
theorem positiveMass_integrable (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) : IntegrableOn (positiveMass f g) (Icc 0 T) := by
  have hi := (finite_gap hf hg le_rfl).time.integrable.const_mul (1 / 2 : ℝ)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change 1 / 2 * total (gap f g) s = positiveMass f g s
  rw [total_gap_eq hf hg hs]
  unfold positiveMass
  ring

/-- Integrating the one-sided bound on free lines controls the
weighted positive part before cancellation of the diagonal terms. -/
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

/-- Both inequalities of the integrated comparison in §2.4, including
the intermediate loss with the common part as its coefficient. -/
theorem positiveMass_comparison (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) (hball : GasBall k R f) (ht : t ∈ Icc 0 T)
    (hT : T < 1) :
    positiveMass f g t ≤ (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ∧
    (∫ s in Icc 0 t, total (sink k (shared f g) (gap f g)) s) ≤
      2 * coefficient R T * ∫ s in Icc 0 t, positiveMass f g s := by
  obtain ⟨hi, he, hb⟩ := majorant_cancellation hf hg hball ht.2 hT
  refine ⟨?_, hb.trans_eq ?_⟩
  · exact (positiveMass_le_majorant hf hg ht hi).trans_eq he
  · have heq : (∫ s in Icc 0 t, total (gap f g) s) =
        ∫ s in Icc 0 t, 2 * positiveMass f g s := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      exact total_gap_eq hf hg ⟨hs.1, hs.2.trans ht.2⟩
    rw [heq, integral_const_mul]
    ring

/-- The comparison inequality in §2.4, integrated over all phase
space and stated directly for the absolute discrepancy. The constant
is uniform in the endpoint `t` of the time integral. -/
theorem gap_bound (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hball : GasBall k R f) (ht : t ∈ Icc 0 T) (hT : T < 1) :
    total (gap f g) t ≤ 2 * coefficient R T * ∫ s in Icc 0 t, total (gap f g) s := by
  obtain ⟨hi,hb⟩ := majorant_bound hf hg hball ht.2 hT
  rw [total_gap_eq hf hg ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((positiveMass_le_majorant hf hg ht hi).trans hb) zero_le_two

end BoltzmannBlowup.Comparison
