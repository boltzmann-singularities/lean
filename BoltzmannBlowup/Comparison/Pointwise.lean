module

public import BoltzmannBlowup.Comparison.Weight
public import BoltzmannBlowup.Comparison.Calculus

/-!
# Comparing the two gases on a line

For §2.4 of Theorem 1 (`theo:main`) write `m = min f g`. We estimate
the positive-part derivative by the signed collision operator on `f`
minus the one on `m`, plus `m ν_{|f-g|}`. This retains the exact coefficient of the
remaining loss in the manuscript. Keeping the two diagonal terms
separate permits direct application of the two collision identities.

Main declarations `gap_nonneg`, `positive_rhs_le` and `line_comparison`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Comparison

/-- Common part on the slab. The truncation at zero outside the slab
keeps this gas in the positive ball at all times. -/
def shared (f g : Gas) (t : ℝ) (x v : Vel) : ℝ := min (f t x v) (max (g t x v) 0)

/-- Absolute difference on each phase slice. -/
def gap (f g : Gas) (t : ℝ) (x v : Vel) : ℝ := |f t x v - g t x v|

/-- The upper bound on the derivative of the positive part. -/
def majorant (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  collisionRhs k f t x v - collisionRhs k (shared f g) t x v + sink k (shared f g) (gap f g) t x v

variable {k : Kernel} {R M t T : ℝ} {data : Vel → Vel → ℝ} {f g : Gas}

/-- The common part inherits the envelope with the same radius. -/
theorem shared_ball (hf : GasBall k R f) (hg : BorelGas g) :
    GasBall k R (shared f g) := by
  refine ⟨Measurable.min hf.1 (Measurable.max hg measurable_const), fun s x v => ?_⟩
  exact ⟨le_min (hf.nonneg _ _ _) (le_max_right _ _),
    (min_le_left _ _).trans (hf.le _ _ _)⟩

/-- Joint measurability of the absolute difference. -/
theorem gap_measurable (hf : BorelGas f) (hg : BorelGas g) : BorelGas (gap f g) := by
  unfold BorelGas gap
  simp_rw [← Real.norm_eq_abs]
  exact (Measurable.sub hf hg).norm

/-- Nonnegativity of the absolute difference. -/
theorem gap_nonneg (f g : Gas) (t : ℝ) (x v : Vel) : 0 ≤ gap f g t x v := abs_nonneg _

private theorem gain_mono (k : Kernel) {f g : Gas} {t : ℝ} {x v : Vel}
    (hn : ∀ w, 0 ≤ f t x w) (hb : ∀ w, f t x w ≤ g t x w)
    (hi : Integrable (gainTerm k (g t x) (g t x) v) collisionMeasure) :
    gain k f f t x v ≤ gain k g g t x v := by
  unfold gain
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) hi
    (Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hn _) (hn _))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (hn _) ((hn _).trans (hb _)))
      (Real.rpow_nonneg (norm_nonneg _) _)

private theorem shared_loss_integrable {x v : Vel} (hn : ∀ w, 0 ≤ g t x w)
    (hf : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w))
    (hg : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g t x w)) :
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * shared f g t x w) := by
  refine (hf.inf hg).congr (Eventually.of_forall fun w => ?_)
  change min (‖v - w‖ ^ k.γ * f t x w) (‖v - w‖ ^ k.γ * g t x w) =
    ‖v - w‖ ^ k.γ * shared f g t x w
  rw [shared, max_eq_left (hn w)]
  have hp := Real.rpow_nonneg (norm_nonneg (v - w)) k.γ
  rcases le_total (f t x w) (g t x w) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hp)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hp)]

private theorem gap_integrable {x v : Vel}
    (hf : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w))
    (hg : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g t x w)) :
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * gap f g t x w) := by
  refine (hf.sub hg).abs.congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.sub_apply, gap, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

private theorem contact_bound {x v : Vel} {h : Gas}
    (hn : ∀ w, 0 ≤ shared f g t x w)
    (hm : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * shared f g t x w))
    (he : shared f g t x v = h t x v)
    (hle : ∀ w, shared f g t x w ≤ h t x w)
    (hgap : ∀ w, h t x w - shared f g t x w ≤ gap f g t x w)
    (hg : Integrable (gainTerm k (h t x) (h t x) v) collisionMeasure)
    (hl : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * h t x w))
    (hi : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * gap f g t x w)) :
    collisionRhs k (shared f g) t x v - collisionRhs k h t x v ≤
      sink k (shared f g) (gap f g) t x v := by
  have h₁ := gain_mono k (f := shared f g) (g := h) (t := t) (x := x) (v := v) hn hle hg
  have h₂ : loss k h t x v - loss k (shared f g) t x v ≤ loss k (gap f g) t x v := by
    unfold loss
    rw [← integral_sub hl hm]
    refine integral_mono (hl.sub hm) hi fun w => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hgap w) (Real.rpow_nonneg (norm_nonneg _) _)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (hn v)
  unfold collisionRhs sink
  rw [← he]
  linarith only [h₁, h₃]

/-- The pointwise comparison with the common-part coefficient in §2.4.
No envelope is needed on either gas at this step. -/
theorem positive_rhs_le {x v : Vel}
    (hfn : ∀ w, 0 ≤ f t x w) (hn : ∀ w, 0 ≤ g t x w)
    (hfG : Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure)
    (hfL : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w))
    (hG : Integrable (gainTerm k (g t x) (g t x) v) collisionMeasure)
    (hL : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g t x w)) :
    (if 0 < f t x v - g t x v then
      collisionRhs k f t x v - collisionRhs k g t x v else 0) ≤ majorant k f g t x v := by
  have hm := shared_loss_integrable (k := k) (f := f) (g := g) (t := t) (x := x) (v := v) hn hfL hL
  have hsn (w : Vel) : 0 ≤ shared f g t x w := le_min (hfn w) (le_max_right _ _)
  have hI := gap_integrable (k := k) (f := f) (g := g) (t := t) (x := x) (v := v) hfL hL
  have he (w : Vel) : shared f g t x w = min (f t x w) (g t x w) := by
    rw [shared, max_eq_left (hn w)]
  unfold majorant
  split
  · next h =>
    have hh : shared f g t x v = g t x v := (he v).trans (min_eq_right (sub_pos.mp h).le)
    have hle (w : Vel) : shared f g t x w ≤ g t x w := (he w).le.trans (min_le_right _ _)
    have hgap (w : Vel) : g t x w - shared f g t x w ≤ gap f g t x w := by
      rw [he, gap, abs_sub_comm]
      rcases le_total (f t x w) (g t x w) with hl | hl
      · rw [min_eq_left hl]
        exact le_abs_self _
      · rw [min_eq_right hl, sub_self]
        exact abs_nonneg _
    linarith only [contact_bound hsn hm hh hle hgap hG hL hI]
  · next h =>
    have hh : shared f g t x v = f t x v :=
      (he v).trans (min_eq_left (sub_nonpos.mp (le_of_not_gt h)))
    have hle (w : Vel) : shared f g t x w ≤ f t x w := min_le_left _ _
    have hgap (w : Vel) : f t x w - shared f g t x w ≤ gap f g t x w := by
      rw [he, gap]
      rcases le_total (f t x w) (g t x w) with hl | hl
      · rw [min_eq_left hl, sub_self]
        exact abs_nonneg _
      · rw [min_eq_right hl]
        exact le_abs_self _
    linarith only [contact_bound hsn hm hh hle hgap
      hfG hfL hI]

/-- Pull a weighted phase integrand back to the initial position
of a free line. -/
def transported (h : Gas) (p : ℝ × Vel × Vel) : ℝ :=
  weighted h p.1 (p.2.1 + p.1 • p.2.2, p.2.2)

/-- On any line shared by the two mild equations, integrate the
positive-part derivative with the constant velocity weight. -/
theorem line_comparison {z : Vel × Vel}
    (hf : ComparisonClass k data M T f) (hg : ComparisonClass k data M T g)
    (hfz : ComparisonBalance k data T f z) (hgz : ComparisonBalance k data T g z)
    (ht : t ∈ Icc 0 T)
    (hI : IntegrableOn (fun s => transported (majorant k f g) (s,z)) (Icc 0 t)) :
    max (transported f (t,z) - transported g (t,z)) 0 ≤
      ∫ s in Icc 0 t, transported (majorant k f g) (s,z) := by
  let F (s : ℝ) := collisionRhs k f s (z.1 + s • z.2) z.2
  let G (s : ℝ) := collisionRhs k g s (z.1 + s • z.2) z.2
  let D (s : ℝ) := bracket z.2 ^ 2 * (F s - G s)
  have hF : IntegrableOn F (Icc 0 T) := hfz.source
  have hG : IntegrableOn G (Icc 0 T) := hgz.source
  have sub {s : ℝ} (hs : s ∈ Icc 0 T) : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ r in Icc 0 s, D r) =
        bracket z.2 ^ 2 * (f s (z.1 + s • z.2) z.2 - g s (z.1 + s • z.2) z.2) := by
    unfold D
    rw [integral_const_mul, integral_sub (hF.mono_set (sub hs)) (hG.mono_set (sub hs)),
      hfz.equation s hs, hgz.equation s hs, add_sub_add_left_eq_sub]
  have ht' : transported f (t,z) - transported g (t,z) = ∫ r in Icc 0 t, D r := by
    rw [he t ht]
    unfold transported weighted
    rw [mul_sub]
  rw [ht']
  have hD : IntegrableOn D (Icc 0 t) :=
    ((hF.mono_set (sub ht)).integrable.sub (hG.mono_set (sub ht))).const_mul _
  refine comparison_positive_integral ht.1 hD hI ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (sub ht) hfz.velocity,
    ae_restrict_of_ae_restrict_of_subset (sub ht) hgz.velocity] with s hs hfv hgv
  have hst := sub ht hs
  simp only [he _ hst, mul_pos_iff_of_pos_left (weight_pos _)]
  have h := positive_rhs_le (k := k) (f := f) (g := g) (t := s) (x := z.1 + s • z.2)
    (v := z.2) (hf.nonneg s hst (z.1 + s • z.2))
    (hg.nonneg s hst (z.1 + s • z.2)) hfv.1 hfv.2 hgv.1 hgv.2
  have hm := mul_le_mul_of_nonneg_left h (weight_pos z.2).le
  rwa [mul_ite, mul_zero] at hm

end BoltzmannBlowup.Comparison
