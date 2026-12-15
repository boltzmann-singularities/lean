module

public import BoltzmannBlowup.Characteristics.GainLine

/-!
# Weighted gain estimates for the mild iteration

The absolute gain of two signed gases bounded by A W and B W has
time integral at most C A B W along each line. The difference of two
quadratic gains has the corresponding Lipschitz bound C (A + B) D W
when the difference of the gases is bounded by D W. The constants are uniform in the
upper endpoint of the time interval.

§2.2, `eq:line` (2.2). Main declarations `weighted_gain_integrable_on`, `integrated_abs_gain_on`
and `integrated_gain_diff_on`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- Joint measurability of the gain integrand with the collision
variables retained. -/
theorem gainTerm_measurable (k : Kernel) {f g : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2)) :
    Measurable (fun z : (ℝ × Vel × Vel) × CollisionSpace =>
      gainTerm k (f z.1.1 z.1.2.1) (g z.1.1 z.1.2.1) z.1.2.2 z.2) := by
  let X := (ℝ × Vel × Vel) × CollisionSpace
  exact Measurable.mul (show Measurable (fun z : X =>
    ‖z.1.2.2 - z.2.1‖ ^ k.γ) by fun_prop) (Measurable.mul
      (hf.comp (show Measurable (fun z : X =>
        (z.1.1,z.1.2.1,postV z.1.2.2 z.2.1 z.2.2.val)) by unfold postV; fun_prop))
      (hg.comp (show Measurable (fun z : X =>
        (z.1.1,z.1.2.1,postW z.1.2.2 z.2.1 z.2.2.val)) by unfold postW; fun_prop)))

/-- Measurability of Q⁺ jointly in time, position and velocity. -/
theorem gain_measurable (k : Kernel) {f g : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2)) :
    Measurable (fun z : ℝ × Vel × Vel => gain k f g z.1 z.2.1 z.2.2) :=
  ((gainTerm_measurable k hf hg).stronglyMeasurable.integral_prod_right'
    (ν := collisionMeasure)).measurable

/-- The two pointwise envelope bounds dominate the absolute value of
the bilinear gain integrand. -/
theorem gainTerm_bound (k : Kernel) {f g : Gas} {A B : ℝ} {s : ℝ} {y : Vel}
    (hf : ∀ w, |f s y w| ≤ A * envelope k s y w)
    (hg : ∀ w, |g s y w| ≤ B * envelope k s y w)
    (v : Vel) (z : CollisionSpace) :
    ‖gainTerm k (f s y) (g s y) v z‖ ≤ A * B *
      gainTerm k (envelope k s y) (envelope k s y) v z := by
  have hp := Real.rpow_nonneg (norm_nonneg (v - z.1)) k.γ
  unfold gainTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_mul, mul_left_comm (A * B)]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_mul_mul_comm A B]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf _))

/-- Absolute integrability in the collision variables at almost every
time on each fixed characteristic. -/
theorem weighted_gain_ae_on (T : ℝ) (k : Kernel) {f g : Gas} {A B : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (gainTerm k (f s (flight t s x v)) (g s (flight t s x v)) v)
        collisionMeasure ∧
      |gain k f g s (flight t s x v) v| ≤
        A * B * gain k (envelope k) (envelope k) s (flight t s x v) v := by
  have h := (envelope_gain_on_line_on T k t x v).1.prod_left_ae
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hs hst
  let y := flight t s x v
  have hmap : Measurable (fun z : CollisionSpace => ((s,y,v),z)) := by fun_prop
  have hm := (gainTerm_measurable k hf hg).comp hmap
  simp only [Function.comp_def] at hm
  have hdom : ∀ᵐ z ∂collisionMeasure,
      ‖gainTerm k (f s y) (g s y) v z‖ ≤ A * B * lineGain k t x v (z,s) :=
    Eventually.of_forall (gainTerm_bound k (f := f) (g := g) (hfB s hst y) (hgB s hst y) v)
  have hi := (hs.const_mul (A * B)).mono' hm.aestronglyMeasurable hdom
  have he := norm_integral_le_of_norm_le (hs.const_mul (A * B)) hdom
  rw [Real.norm_eq_abs, integral_const_mul] at he
  exact ⟨hi, he⟩

/-- Specialisation of `weighted_gain_ae_on` to `[0,2]`. -/
theorem weighted_gain_ae (k : Kernel) {f g : Gas} {A B : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 2),
      Integrable (gainTerm k (f s (flight t s x v)) (g s (flight t s x v)) v)
        collisionMeasure ∧
      |gain k f g s (flight t s x v) v| ≤
        A * B * gain k (envelope k) (envelope k) s (flight t s x v) v :=
  weighted_gain_ae_on 2 k hf hg hfB hgB t x v

/-- Time integrability on the entire interval of mild continuation. -/
theorem weighted_gain_integrable_on (T : ℝ) (k : Kernel) {f g : Gas} {A B : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f g s (flight t s x v) v) (Icc 0 T) := by
  have hp : Measurable (fun s : ℝ => (s,flight t s x v,v)) := by
    unfold flight
    fun_prop
  have hm := (gain_measurable k hf hg).comp hp
  simp only [Function.comp_def] at hm
  have hi := (envelope_gain_on_line_on T k t x v).2.1.integrable.const_mul (A * B)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [weighted_gain_ae_on T k hf hg hfB hgB t x v] with s hs
  rw [Real.norm_eq_abs]
  exact hs.2

/-- Specialisation of `weighted_gain_integrable_on` to `[0,2]`. -/
theorem weighted_gain_integrable (k : Kernel) {f g : Gas} {A B : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f g s (flight t s x v) v) (Icc 0 2) :=
  weighted_gain_integrable_on 2 k hf hg hfB hgB t x v

/-- Weighted bilinear bound for the absolute gain integrated on any
subinterval, with the constant from the smallness criterion. -/
theorem integrated_abs_gain_on (T : ℝ) (k : Kernel) {f g : Gas} {A B : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    (∫ s in Icc u t, |gain k f g s (flight t s x v) v|) ≤
      SmallData.lineConstant * A * B * envelope k t x v := by
  have hi := (weighted_gain_integrable_on T k hf hg hfB hgB t x v).integrable.abs
  obtain ⟨-, hI, hbound⟩ := envelope_gain_on_line_on T k t x v
  have hsub : Icc u t ⊆ Icc 0 T := Icc_subset_Icc hu ht
  refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (ae_of_all volume hsub)).trans ?_
  have hdom := (weighted_gain_ae_on T k hf hg hfB hgB t x v).mono fun _ hs => hs.2
  refine (integral_mono_ae hi (hI.integrable.const_mul (A * B)) hdom).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hbound (mul_nonneg hA hB)).trans_eq ?_
  unfold SmallData.lineConstant
  ring

/-- Specialisation of `integrated_abs_gain_on` to `[0,2]`. -/
theorem integrated_abs_gain (k : Kernel) {f g : Gas} {A B : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    (∫ s in Icc u t, |gain k f g s (flight t s x v) v|) ≤
      SmallData.lineConstant * A * B * envelope k t x v :=
  integrated_abs_gain_on 2 k hf hg hfB hgB hA hB hu ht x v

/-- Lipschitz bound for the quadratic gain. The absolute value is
inside the time integral, so this also handles bounded damping factors. -/
theorem integrated_gain_diff_on (T : ℝ) (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    (∫ s in Icc u t, |gain k f f s (flight t s x v) v - gain k g g s (flight t s x v) v|) ≤
      SmallData.lineConstant * (A + B) * D * envelope k t x v := by
  have hsub : Icc u t ⊆ Icc 0 T := Icc_subset_Icc hu ht
  have hm : Measurable (fun z : ℝ × Vel × Vel => (f-g) z.1 z.2.1 z.2.2) := hf.sub hg
  have hff := (weighted_gain_integrable_on T k hf hf hfB hfB t x v).mono_set hsub
  have hgg := (weighted_gain_integrable_on T k hg hg hgB hgB t x v).mono_set hsub
  have hdf := (weighted_gain_integrable_on T k (f := f-g) hm hf hd hfB t x v).mono_set hsub
  have hgd := (weighted_gain_integrable_on T k (g := f-g) hg hm hgB hd t x v).mono_set hsub
  refine (integral_mono_ae (hff.integrable.sub hgg.integrable).abs
    (hdf.integrable.abs.add hgd.integrable.abs) ?_).trans ?_
  · apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [weighted_gain_ae_on T k hf hf hfB hfB t x v,
      weighted_gain_ae_on T k hg hg hgB hgB t x v,
      weighted_gain_ae_on T k (f := f-g) hm hf hd hfB t x v,
      weighted_gain_ae_on T k (g := f-g) hg hm hgB hd t x v] with s hs₁ hs₂ hs₃ hs₄
    change |gain k f f s (flight t s x v) v - gain k g g s (flight t s x v) v| ≤
      |gain k (f-g) f s (flight t s x v) v| + |gain k g (f-g) s (flight t s x v) v|
    refine le_trans ?_ (abs_add_le _ _)
    apply le_of_eq
    congr 1
    unfold gain
    rw [← integral_sub hs₁.1 hs₂.1, ← integral_add hs₃.1 hs₄.1]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [gainTerm, Pi.sub_apply]
    ring
  · simp only [Pi.add_apply]
    rw [integral_add hdf.integrable.abs hgd.integrable.abs]
    refine (add_le_add
      (integrated_abs_gain_on T k (f := f-g) hm hf hd hfB hD hA hu ht x v)
      (integrated_abs_gain_on T k (g := f-g) hg hm hgB hd hB hD hu ht x v)).trans_eq ?_
    ring

/-- Specialisation of `integrated_gain_diff_on` to `[0,2]`. -/
theorem integrated_gain_diff (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    (∫ s in Icc u t, |gain k f f s (flight t s x v) v - gain k g g s (flight t s x v) v|) ≤
      SmallData.lineConstant * (A + B) * D * envelope k t x v :=
  integrated_gain_diff_on 2 k hf hg hfB hgB hd hA hB hD hu ht x v

end BoltzmannBlowup
