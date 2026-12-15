module

public import BoltzmannBlowup.Fluid.Averaging.Control

/-!
# Localization of the bounded normalizations

For the averages of Remark 4 in `sec:conclude`, two nested boxes keep
all forward flights in the time domain of the solution. Compact
velocity support of the test bounds their spatial displacements.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Averaging

variable {U V C E s ε : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {G : Gas} {ψ : Vel → ℝ}

/-- A velocity test supported in the ball of radius V and bounded in absolute value by C. -/
structure Window (ψ : Vel → ℝ) (V C : ℝ) : Prop where
  /-- Measurability of the velocity test. -/
  measurable : Measurable ψ
  /-- Positive upper bound. -/
  positive : 0 < C
  /-- The uniform bound. -/
  bound : ∀ v, |ψ v| ≤ C
  /-- The test vanishes outside the ball. -/
  support : ∀ v, V < ‖v‖ → ψ v = 0

/-- Compactly supported continuous tests satisfy the window conditions at a large radius. -/
theorem window_exists (hψ : Continuous ψ) (hk : HasCompactSupport ψ) (R : ℝ) :
    ∃ V ≥ R, ∃ C, Window ψ V C := by
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.mp hk.isCompact.isBounded
  obtain ⟨A, hA⟩ := hk.exists_bound_of_continuous hψ
  refine ⟨max R L, le_max_left _ _, max 1 A,
    ⟨hψ.measurable, lt_max_of_lt_left zero_lt_one, fun v => ?_, fun v hv => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact le_max_of_le_right (hA _)
  · exact image_eq_zero_of_notMem_tsupport fun hx =>
      (not_lt_of_ge (le_max_of_le_right (hL v hx))) hv

/-- The localized weighted density on a double spatial ball. -/
def cut (U V : ℝ) (ψ : Vel → ℝ) (G : Gas) (p : ST × Vel) : ℝ :=
  ((region U (V + V) ×ˢ closedBall (0 : Vel) V).indicator
    (fun q : ST × Vel => ψ q.2 * G q.1.1 q.1.2 q.2)) p

/-- Measurability of the localized density follows from continuity on the physical slab. -/
theorem cut_measurable (U : ℝ) (hψ : Window ψ V C) (hG : Mild.Joint (Ici 0) G) :
    Measurable (cut U V ψ G) := by
  have hc : Continuous (fun p : ST × Vel => G (max 0 p.1.1) p.1.2 p.2) :=
    ContinuousOn.comp_continuous hG
      (f := fun p : ST × Vel => (max 0 p.1.1, p.1.2, p.2)) (by fun_prop)
      (fun _ => ⟨le_max_left _ _, trivial⟩)
  have hm := ((hψ.measurable.comp measurable_snd).mul hc.measurable).indicator
    ((region_compact U (V + V)).measurableSet.prod (measurableSet_closedBall
      (x := (0 : Vel)) (ε := V)))
  convert hm using 1
  funext p
  by_cases hp : p ∈ region U (V + V) ×ˢ closedBall (0 : Vel) V
  · simp only [cut, indicator_of_mem hp, max_eq_right (mem_region.mp hp.1).1.1,
      Pi.mul_apply, Function.comp_apply]
  simp only [cut, indicator_of_notMem hp]

/-- Inside the enlarged spatial box and the velocity support the density is unchanged. -/
theorem cut_eq {z : ST} {v : Vel} (hz : z ∈ region U (V + V)) (hv : ‖v‖ ≤ V) :
    cut U V ψ G (z,v) = ψ v * G z.1 z.2 v := by
  exact indicator_of_mem (show (z,v) ∈ region U (V + V) ×ˢ closedBall (0 : Vel) V from
    ⟨hz, by simpa using hv⟩) _

/-- The velocity integral of a localized density agrees with the desired average. -/
theorem project_cut (hψ : Window ψ V C) {z : ST} (hz : z ∈ region U (V + V)) :
    project V (cut U V ψ G) z = average ψ G z := by
  rw [project, average, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall (0 : Vel) V) (f := fun v => ψ v * G z.1 z.2 v)
    (fun v hv => by
      rw [hψ.support v (by simpa using hv), zero_mul])]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_closedBall).mono
    fun v hv => cut_eq hz (by simpa using hv))

/-- Both the absolute bound and the integrated square bound are uniform on any fixed box. -/
theorem FlightFamily.localized (h : FlightFamily e F) (hU : 0 < U) (hV : 0 < V)
    (hψ : Window ψ V C) :
    ∃ D L : ℝ, 0 < L ∧ ∀ n, Packet (volume.prod (BV V)) D (cut U V ψ (F n)) ∧
      Energy.SquareBound (volume.prod (BV V)) (cut U V ψ (F n)) L := by
  obtain ⟨B, hb, hB⟩ := h.bounded U (V + V) hU (by positivity)
  let K := region U (V + V) ×ˢ closedBall (0 : Vel) V
  have hk : IsCompact K := (region_compact _ _).prod (isCompact_closedBall _ _)
  let μ := (volume : Measure ST).prod (BV V)
  let D := C * B
  have hd := mul_pos hψ.positive hb
  let L := μ.real K * D ^ 2
  have hi : Integrable (K.indicator (fun _ => D ^ 2)) μ :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  refine ⟨D, L + 1, by unfold L; positivity, fun n => ?_⟩
  have hm := cut_measurable U hψ (h.joint n)
  have hz (p : ST × Vel) (hp : p ∉ K) : cut U V ψ (F n) p = 0 :=
    indicator_of_notMem hp _
  have hh (p : ST × Vel) : |cut U V ψ (F n) p| ≤ D := by
    by_cases hp : p ∈ K
    · obtain ⟨ht, hx⟩ := mem_region.mp hp.1
      have hv : ‖p.2‖ ≤ V := by simpa using hp.2
      rw [show cut U V ψ (F n) p = ψ p.2 * F n p.1.1 p.1.2 p.2 from cut_eq hp.1 hv, abs_mul]
      exact mul_le_mul (hψ.bound _) (hB n _ ht _ _ hx (by linarith)) (abs_nonneg _) hψ.positive.le
    rw [hz p hp, abs_zero]
    exact hd.le
  constructor
  · refine ⟨hm, ?_, hh⟩
    refine ((integrableOn_const (C := D) hk.measure_lt_top.ne).integrable_indicator hk.measurableSet).mono'
      hm.aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp, Real.norm_eq_abs]
      exact hh p
    rw [indicator_of_notMem hp, hz p hp, norm_zero]
  refine Energy.SquareBound.of_le hm hi (.of_forall fun p => ?_) ?_
  · by_cases hp : p ∈ K
    · rw [indicator_of_mem hp, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh p) _
    simp [hp, hz p hp]
  rw [integral_indicator hk.measurableSet, setIntegral_const, smul_eq_mul]
  exact le_add_of_nonneg_right zero_le_one

end BoltzmannBlowup.Fluid.Averaging
