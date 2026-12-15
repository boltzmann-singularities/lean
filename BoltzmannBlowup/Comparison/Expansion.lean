module

public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Comparison.Pointwise

/-!
# The expanded positive-part estimate in §2.4

Writing `m = shared f g`, `p = positiveGap f g` and `n = positiveGap g f`,
we have `f = m + p` and `g = m + n` on the comparison slab. The symmetry
of the gain gives the coefficient two in front of the mixed term.
Theorem `majorant_expansion` identifies the expression used for diagonal
cancellation with the one in the manuscript. Theorem `positive_rhs_le_expanded`
gives the resulting pointwise inequality for (1.1), `eq:boltzmann`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannBlowup.Comparison

/-- The excess of the first gas over the second, denoted by `a₊` in §2.4.
Reversing the arguments gives `a₋`. -/
def positiveGap (f g : Gas) (t : ℝ) (x v : Vel) : ℝ := max (f t x v - g t x v) 0

variable {k : Kernel} {R t : ℝ} {x v : Vel} {f g : Gas}

/-- Taking the positive part of a difference preserves joint measurability. -/
theorem positiveGap_measurable (hf : BorelGas f) (hg : BorelGas g) :
    BorelGas (positiveGap f g) :=
  Measurable.max (Measurable.sub hf hg) measurable_const

private theorem velocity_split (f g : Gas) (hn : ∀ w, 0 ≤ g t x w) (w : Vel) :
    f t x w = shared f g t x w + positiveGap f g t x w ∧
    g t x w = shared f g t x w + positiveGap g f t x w ∧
    gap f g t x w = positiveGap f g t x w + positiveGap g f t x w := by
  simp only [shared, max_eq_left (hn w), positiveGap, gap]
  rcases le_total (f t x w) (g t x w) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨by ring, by ring, by ring⟩
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨by ring, by ring, by ring⟩

private theorem gain_slice_integrable {a b : Gas} (ha : BorelGas a) (hb : BorelGas b)
    (hA : ∀ w, |a t x w| ≤ R * envelope k t x w)
    (hB : ∀ w, |b t x w| ≤ R * envelope k t x w) (v : Vel) :
    Integrable (gainTerm k (a t x) (b t x) v) collisionMeasure := by
  have hmap : Measurable (fun z : CollisionSpace => ((t,x,v),z)) := by fun_prop
  have hm := (gainTerm_measurable k ha hb).comp hmap
  exact ((envelope_gain_instant k t x v).1.const_mul (R * R)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall (gainTerm_bound k (f := a) (g := b) hA hB v))

/-- The gain of the first gas splits into two diagonal gains and twice
the mixed gain. Both inputs to the mixed gain are bounded by the first gas. -/
theorem gain_expansion (hf : GasBall k R f) (hg : BorelGas g) (hn : ∀ w, 0 ≤ g t x w)
    (v : Vel) :
    gain k f f t x v = gain k (shared f g) (shared f g) t x v +
      2 * gain k (shared f g) (positiveGap f g) t x v +
      gain k (positiveGap f g) (positiveGap f g) t x v := by
  let m := shared f g
  let p := positiveGap f g
  have hm : GasBall k R m := shared_ball hf hg
  have hp : BorelGas p := positiveGap_measurable hf.1 hg
  have he (w : Vel) : f t x w = m t x w + p t x w := (velocity_split f g hn w).1
  have hb (w : Vel) : |p t x w| ≤ R * envelope k t x w := by
    have hn' : 0 ≤ p t x w := le_max_right _ _
    rw [abs_of_nonneg hn']
    exact (le_add_of_nonneg_left (hm.nonneg t x w)).trans
      ((he w).symm.le.trans (hf.le t x w))
  have hmm := hm.gain_integrable t x v
  have hmp := gain_slice_integrable hm.1 hp (hm.abs_le t x) hb v
  have hpm := gain_slice_integrable hp hm.1 hb (hm.abs_le t x) v
  have hpp := gain_slice_integrable hp hp hb hb v
  have h : gain k f f t x v = gain k m m t x v + gain k m p t x v +
      gain k p m t x v + gain k p p t x v := by
    unfold gain
    rw [← integral_add' hmm hmp, ← integral_add' (hmm.add hmp) hpm,
      ← integral_add' ((hmm.add hmp).add hpm) hpp]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, gainTerm, he]
    ring
  change gain k f f t x v = gain k m m t x v + 2 * gain k m p t x v + gain k p p t x v
  rw [h, gain_comm k p m t x v]
  ring

/-- The frequency of the absolute gap has two contributions. The positive
excess contributes the difference of the frequencies of `f` and the minimum. -/
theorem loss_gap_expansion (hf : GasBall k R f) (hg : BorelGas g) (hn : ∀ w, 0 ≤ g t x w)
    (ht : t ≠ 1) (hL : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g t x w)) :
    loss k (gap f g) t x v = loss k f t x v - loss k (shared f g) t x v +
      loss k (positiveGap g f) t x v := by
  have hfL := hf.loss_integrable ht x v
  have hm := (shared_ball hf hg).loss_integrable ht x v
  have hnL : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * positiveGap g f t x w) := by
    refine (hL.sub hm).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, (velocity_split f g hn w).2.1]
    ring
  unfold loss
  rw [← integral_sub' hfL hm, ← integral_add' (hfL.sub hm) hnL]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, (velocity_split f g hn w).2.2,
    (velocity_split f g hn w).1]
  ring

/-- The comparison majorant is exactly the right hand side displayed in §2.4.
Only the first gas needs an envelope. Its loss is integrable away from time one. -/
theorem majorant_expansion (hf : GasBall k R f) (hg : BorelGas g) (hn : ∀ w, 0 ≤ g t x w)
    (ht : t ≠ 1) (hL : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g t x w)) :
    majorant k f g t x v =
      2 * gain k (shared f g) (positiveGap f g) t x v +
        gain k (positiveGap f g) (positiveGap f g) t x v -
        positiveGap f g t x v * loss k f t x v +
        shared f g t x v * loss k (positiveGap g f) t x v := by
  unfold majorant collisionRhs sink
  rw [gain_expansion hf hg hn v, loss_gap_expansion hf hg hn ht hL,
    (velocity_split f g hn v).1]
  ring

/-- The first comparison inequality of §2.4 in its expanded form, including
the branch where the positive part vanishes. -/
theorem positive_rhs_le_expanded (hf : GasBall k R f) (hg : BorelGas g)
    (hn : ∀ w, 0 ≤ g t x w) (ht : t ≠ 1)
    (hG : Integrable (gainTerm k (g t x) (g t x) v) collisionMeasure)
    (hL : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g t x w)) :
    (if 0 < f t x v - g t x v then
      collisionRhs k f t x v - collisionRhs k g t x v else 0) ≤
      2 * gain k (shared f g) (positiveGap f g) t x v +
        gain k (positiveGap f g) (positiveGap f g) t x v -
        positiveGap f g t x v * loss k f t x v +
        shared f g t x v * loss k (positiveGap g f) t x v := by
  exact (positive_rhs_le (k := k) (f := f) (g := g) (t := t) (x := x) (v := v)
    (hf.nonneg t x) hn (hf.gain_integrable t x v) (hf.loss_integrable ht x v) hG hL).trans_eq
      (majorant_expansion hf hg hn ht hL)

end BoltzmannBlowup.Comparison
