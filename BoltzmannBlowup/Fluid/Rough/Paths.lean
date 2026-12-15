module

public import BoltzmannBlowup.Fluid.Rough.Smooth

/-!
# From a weak target to smooth spatial profiles

The mollification radius in physical space is T−t. Along a path in
`eq:profile` its rescaled radius becomes r s. This keeps continuity
of each path and gives an error tending to zero at the observation
time s=1, uniformly by the finite nets of (H).

Remark 2 after Theorem 1. Main declarations
`regularise`, `path_eq`, `path_cont`, `gap_limit`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

/-- Mollify a target at the physical translation scale T−t. -/
def regularise (T : ℝ) (w : Field) : Field := fun t => moll (T-t) (w t)

variable {T r s t : ℝ} {w : Field} {dw : Gradient}

/-- The regularised field takes values in the smooth profile space. -/
theorem regular_mem (hw : RoughProfile T w dw) (ht : t ∈ Ico 0 T) :
    MemX (regularise T w t) :=
  moll_mem (sub_pos.mpr ht.2) (hw.mem t ht) (hw.weak t ht)

/-- Smoothing preserves divergence at each point. -/
theorem regular_div (hw : RoughProfile T w dw) (ht : t ∈ Ico 0 T) :
    solenoidal (regularise T w t) :=
  moll_div (sub_pos.mpr ht.2) (hw.mem t ht) (hw.weak t ht) (hw.div t ht)

/-- The classical derivative graph of the regularised path equals
the averaged rough path at spatial radius r s. -/
theorem path_eq (hw : RoughProfile T w dw) (hr : r ∈ scaleRange T)
    (hs : s ∈ profileWindow) :
    classical (profilePath T (regularise T w) r s) =
      average (r*s) (path T w dw r s) := by
  have hr' := hr.1
  have hs' : 0 < s := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hs.1
  have ha : (T - (T - r^2*s)) / r = r*s := by field_simp; ring
  have ht := profile_time hr hs
  rw [← classical_moll (mul_pos hr' hs') (finite_path hw hr hs)
    ((hw.weak _ ht).dilate hr')]
  unfold profilePath regularise
  rw [rescale_moll hr', ha]
  rfl

/-- Distance between two regularised paths in the original X norm. -/
theorem path_dist (hw : RoughProfile T w dw) {b : ℝ} (hr : r ∈ scaleRange T)
    (hb : b ∈ scaleRange T) {σ : ℝ} (hs : s ∈ profileWindow) (hσ : σ ∈ profileWindow) :
    xNorm (profilePath T (regularise T w) r s - profilePath T (regularise T w) b σ) =
      size (average (r*s) (path T w dw r s) - average (b*σ) (path T w dw b σ)) := by
  have h (a y : ℝ) (ha : a ∈ scaleRange T) (hy : y ∈ profileWindow) :
      MemX (profilePath T (regularise T w) a y) :=
    (regular_mem hw (profile_time ha hy)).rescale ha.1
  rw [← size_classical, classical_sub (h r s hr hs).differentiable (h b σ hb hσ).differentiable,
    path_eq hw hr hs, path_eq hw hb hσ]

/-- Strong continuity of the regularised paths. -/
theorem path_cont (hw : RoughProfile T w dw) (hr : r ∈ scaleRange T)
    (hs : s ∈ profileWindow) :
    Tendsto (fun y => xNorm (profilePath T (regularise T w) r y -
      profilePath T (regularise T w) r s)) (𝓝[profileWindow] s) (𝓝 0) := by
  have ht : Tendsto (fun y => r*y) (𝓝[profileWindow] s) (𝓝 (r*s)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hm : ∀ᶠ y in 𝓝[profileWindow] s, FiniteX (path T w dw r y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact finite_path hw hr hy
  refine (joint (finite_path hw hr hs) hm
    (hw.continuous r hr s hs) ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (path_dist hw hr hr hy hs).symm

/-- Rescaled error of the regularisation. -/
def gap (T : ℝ) (w : Field) (dw : Gradient) : ℝ → Data :=
  error T (regularise T w) w dw

/-- Both parts of the regularisation error have finite norms. -/
theorem gap_mem (hw : RoughProfile T w dw) (ht : t ∈ Ico 0 T) :
    FiniteX (gap T w dw t) := by
  have h := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  exact (finite_classical ((regular_mem hw ht).rescale h)).sub ((hw.mem t ht).dilate h)

/-- The regularisation error equals the averaging error at s=1. -/
theorem gap_eq (hw : RoughProfile T w dw) (ht : t < T) (hr : ell T t ∈ scaleRange T) :
    gap T w dw t =
      average (ell T t) (path T w dw (ell T t) 1) - path T w dw (ell T t) 1 := by
  have h := path_eq hw hr (show (1:ℝ) ∈ profileWindow by norm_num [profileWindow])
  rw [profilePath_one _ ht.le, mul_one] at h
  rw [← h]
  unfold gap error path ell
  rw [Real.sq_sqrt (sub_nonneg.mpr ht.le), mul_one, sub_sub_cancel]

/-- Every positive terminal time is approached from within the
physical time interval. -/
theorem eventually_time (hT : 0 < T) : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
    with t ht hp
  exact ⟨le_of_lt hp, ht⟩

/-- Finite rough path nets make the averaging error tend to zero on
the entire family of centred rescalings. -/
theorem gap_limit (hT : 0 < T) (hw : RoughProfile T w dw) :
    Tendsto (fun t => size (gap T w dw t)) (𝓝[<] T) (𝓝 0) := by
  have ht : Tendsto (ell T) (𝓝[<] T) (𝓝 0) := by
    simpa only [ell, sub_self, Real.sqrt_zero] using
      ((show Continuous (ell T) by unfold ell; fun_prop).continuousWithinAt
        (x := T) (s := Iio T)).tendsto
  have hs : (1:ℝ) ∈ profileWindow := by norm_num [profileWindow]
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨R, hr, hn⟩ := hw.net (δ/4) (by positivity)
  have hf : ∀ᶠ t in 𝓝[<] T, ∀ b ∈ R, size (average (ell T t) (path T w dw b 1) -
      path T w dw b 1) < δ/2 :=
    R.finite_toSet.eventually_all.mpr fun b hb =>
      ((average_limit (finite_path hw (hr b hb) hs)).comp ht).eventually_lt_const (by positivity)
  filter_upwards [self_mem_nhdsWithin, eventually_ell_mem hT, hf] with t h₁ h₂ h₃
  obtain ⟨b, hb, he⟩ := hn _ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (size_nonneg _), gap_eq hw h₁ h₂]
  have h := average_error (finite_path hw h₂ hs) (finite_path hw (hr b hb) hs) (ell T t)
  linarith only [h, he 1 hs, h₃ b hb]

end BoltzmannBlowup.Fluid.Rough
