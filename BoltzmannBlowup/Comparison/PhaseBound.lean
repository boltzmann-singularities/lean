module

public import BoltzmannBlowup.Comparison.Integral

/-!
# Phase integrals in the comparison before focusing

For Theorem 1 (`theo:main`, §2.4), subtract the two diagonal collision
operators of (1.1), `eq:boltzmann`, and add the loss of the common part
against the absolute discrepancy. Each term has a finite integral
against the mass and energy weight. The two diagonal integrals vanish.
Keeping track of the common part also bounds the integral of the
absolute value, uniformly on each closed slab before time one.

Main declarations `phase_source`, `phase_shared_gap`, `comparison_phase_refined`
and `comparison_phase`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Comparison

variable {k : Kernel} {R s T : ℝ} {f g : Gas}

/-- On a phase slice before focusing, the signed collision operator
of (1.1), `eq:boltzmann`, has zero weighted integral. The sum of
the gain and loss bounds its weighted absolute integral (§2.4). -/
theorem phase_source (hf : GasBall k R f)
    (hi : Integrable (weighted f s) (volume.prod volume)) (hs : s ≤ T) (hT : T < 1) :
    Integrable (weighted (collisionRhs k f) s) (volume.prod volume) ∧
    total (collisionRhs k f) s = 0 ∧
    (∫ z, ‖weighted (collisionRhs k f) s z‖ ∂volume.prod volume) ≤
      2 * coefficient R T * total f s := by
  obtain ⟨hL, hB⟩ := weighted_loss hf hf.1 (hf.nonneg s) hi hs hT
  obtain ⟨hG, he⟩ := gain_balance hf (hs.trans_lt hT).ne hL
  have h : weighted (collisionRhs k f) s =
      weighted (gain k f f) s - weighted (sink k f f) s := by
    funext z
    simp only [weighted, collisionRhs, sink, Pi.sub_apply, mul_sub]
  unfold total at he hB ⊢
  rw [h]
  refine ⟨hG.sub hL, by rw [integral_sub' hG hL, he, sub_self], ?_⟩
  refine (integral_mono (hG.sub hL).norm (hG.add hL) ?_).trans ?_
  · intro z
    have hg := weighted_nonneg (hf.gain_nonneg s) z
    have hl := weighted_nonneg (sink_nonneg k (hf.nonneg s) (hf.nonneg s)) z
    simp only [Pi.sub_apply, Pi.add_apply]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg, abs_of_nonneg hl]
  · rw [integral_add' hG hL, he, mul_assoc (2 : ℝ) (coefficient R T), two_mul]
    exact add_le_add hB hB

variable {data : Vel → Vel → ℝ} {M : ℝ}

/-- The common part in §2.4 of Theorem 1 (`theo:main`) has a finite
weighted moment. Twice this moment plus the weighted discrepancy is
the sum of the two conserved moments. -/
theorem phase_shared_gap (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) (hs : s ∈ Icc (0 : ℝ) T) :
    Integrable (weighted (shared f g) s) (volume.prod volume) ∧
    2 * total (shared f g) s + total (gap f g) s = 2 * M := by
  have hF : Integrable (weighted f s) (volume.prod volume) := hf.moment s hs
  have hG : Integrable (weighted g s) (volume.prod volume) := hg.moment s hs
  have hD := (finite_gap hf hg le_rfl).slice s hs
  have hm : BorelGas (shared f g) :=
    Measurable.min hf.borel (Measurable.max hg.borel measurable_const)
  have hn (x v : Vel) : 0 ≤ shared f g s x v :=
    le_min (hf.nonneg s hs x v) (le_max_right _ _)
  have hI : Integrable (weighted (shared f g) s) (volume.prod volume) := by
    refine hF.mono' (weighted_slice hm s).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg hn z)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg (bracket z.2))
  have he : (fun z => 2 * weighted (shared f g) s z) + weighted (gap f g) s =
      weighted f s + weighted g s := by
    funext z
    simp only [Pi.add_apply, weighted, shared, gap, max_eq_left (hg.nonneg s hs z.1 z.2)]
    rcases le_total (f s z.1 z.2) (g s z.1 z.2) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hfm : total f s = M := hf.conserved s hs
  have hgm : total g s = M := hg.conserved s hs
  refine ⟨hI, ?_⟩
  unfold total at hfm hgm ⊢
  rw [← integral_const_mul, ← integral_add' (hI.const_mul 2) hD, he,
    integral_add' hF hG, hfm, hgm, two_mul]

/-- For Theorem 1 (`theo:main`, §2.4), the integral of the comparison
source is controlled by the positive part. The common part and the
gap have complementary weighted masses. This improves the absolute
integral bound to four times the slab coefficient times the moment. -/
theorem comparison_phase_refined (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) (hball : GasBall k R f)
    (hT : T < 1) (hs : s ∈ Icc (0 : ℝ) T) :
    Integrable (weighted (majorant k f g) s) (volume.prod volume) ∧
    (∫ z, weighted (majorant k f g) s z ∂volume.prod volume) ≤
      2 * coefficient R T * positiveMass f g s ∧
    (∫ z, ‖weighted (majorant k f g) s z‖ ∂volume.prod volume) ≤
      4 * coefficient R T * M := by
  have hm := shared_ball hball hg.borel
  obtain ⟨hmi, hsum⟩ := phase_shared_gap hf hg hs
  obtain ⟨hA, hzA, huA⟩ := phase_source (s := s) hball (hf.moment s hs) hs.2 hT
  obtain ⟨hB, hzB, huB⟩ := phase_source hm hmi hs.2 hT
  obtain ⟨hC, huC⟩ := weighted_loss hm (gap_measurable hf.borel hg.borel)
    (gap_nonneg f g s) ((finite_gap hf hg le_rfl).slice s hs) hs.2 hT
  have hM : total f s = M := hf.conserved s hs
  have hgap : total (gap f g) s = 2 * positiveMass f g s := total_gap_eq hf hg hs
  have hw : weighted (majorant k f g) s =
      weighted (collisionRhs k f) s - weighted (collisionRhs k (shared f g)) s +
      weighted (sink k (shared f g) (gap f g)) s := by
    funext z
    simp only [weighted, majorant, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
  rw [hw]
  refine ⟨(hA.sub hB).add hC, ?_, ?_⟩
  · unfold total at hzA hzB
    rw [integral_add' (hA.sub hB) hC, integral_sub' hA hB, hzA, hzB, sub_zero, zero_add]
    refine huC.trans_eq ?_
    rw [hgap]
    ring
  · refine (integral_mono ((hA.sub hB).add hC).norm ((hA.norm.add hB.norm).add hC) ?_).trans ?_
    · intro z
      have hp := weighted_nonneg (sink_nonneg k (hm.nonneg s) (gap_nonneg f g s)) z
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
        ((Real.norm_eq_abs _).trans (abs_of_nonneg hp)).le)
    rw [integral_add' (hA.norm.add hB.norm) hC, integral_add' hA.norm hB.norm]
    refine (add_le_add (add_le_add huA huB) huC).trans_eq ?_
    calc
      _ = 2 * coefficient R T * total f s +
          coefficient R T * (2 * total (shared f g) s + total (gap f g) s) := by ring
      _ = 4 * coefficient R T * M := by rw [hsum, hM]; ring

/-- The phase comparison of Theorem 1 (`theo:main`, §2.4), including
the uniform absolute integral bound with a factor of six for the
sum of the two diagonal sources and the mixed loss.
Only the first gas requires the envelope of (2.6), `eq:bounds`. -/
theorem comparison_phase (hf : ComparisonClass k data M T f)
    (hg : ComparisonClass k data M T g) (hball : GasBall k R f)
    (hT : T < 1) (hs : s ∈ Icc (0 : ℝ) T) :
    Integrable (weighted (majorant k f g) s) (volume.prod volume) ∧
    (∫ z, weighted (majorant k f g) s z ∂volume.prod volume) ≤
      2 * coefficient R T * positiveMass f g s ∧
    (∫ z, ‖weighted (majorant k f g) s z‖ ∂volume.prod volume) ≤
      6 * coefficient R T * M := by
  obtain ⟨hi, hb, hn⟩ := comparison_phase_refined hf hg hball hT hs
  have hM : 0 ≤ M := by
    rw [← hf.conserved s hs]
    exact integral_nonneg (weighted_nonneg (hf.nonneg s hs))
  have hc := coefficient_nonneg hball.radius_nonneg T
  exact ⟨hi, hb, hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6) hc) hM)⟩

end BoltzmannBlowup.Comparison
