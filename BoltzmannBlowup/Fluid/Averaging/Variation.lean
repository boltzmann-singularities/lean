module

public import BoltzmannBlowup.Fluid.Averaging.Localization

/-!
# Short-flight control for the localized averages

Remark 4 (`sec:conclude`). The displacement of either the testing
box or a flight of length at most one is absorbed by the larger boxes.
Consequently no derivative of a space-time cutoff enters the error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Averaging

variable {U R V D C E s e : ℝ} {G : Gas} {ψ : Vel → ℝ} {w : ST → ℝ}

/-- The integral flight change is well defined on the compact box. -/
theorem change_integrable (hG : Mild.Joint (Ici 0) G) (he : 0 ≤ e) (hs : 0 ≤ s) (U R : ℝ) :
    Integrable (fun p => |change e s G p|) (phaseBox U R) := by
  let K := region U R ×ˢ closedBall (0 : Vel) R
  have hc : ContinuousOn (change e s G) K := by
    refine (ContinuousOn.comp hG
      (f := fun p : ST × Vel => (p.1.1 + e * s, p.1.2 + s • p.2, p.2)) (by fun_prop)
      ?_).sub (ContinuousOn.comp hG
      (f := fun p : ST × Vel => (p.1.1, p.1.2, p.2)) (by fun_prop) ?_)
    · exact fun _ hp => ⟨add_nonneg (mem_region.mp hp.1).1.1 (mul_nonneg he hs), trivial⟩
    exact fun _ hp => ⟨(mem_region.mp hp.1).1.1, trivial⟩
  rw [phaseBox, box_eq, BV, Measure.prod_restrict]
  exact hc.abs.integrableOn_compact ((region_compact _ _).prod (isCompact_closedBall _ _))

/-- Effect of a bounded forward flight on the localization region. -/
theorem travel_mem (he : e ∈ Icc 0 E) (hs : s ∈ Icc 0 1) {z : ST} {v : Vel}
    (hz : z ∈ region U V) (hv : ‖v‖ ≤ V) :
    z + travel e s v ∈ region (U + E) (V + V) := by
  obtain ⟨ht, hx⟩ := mem_region.mp hz
  refine mem_region.mpr
    ⟨⟨add_nonneg ht.1 (mul_nonneg he.1 hs.1),
      add_le_add ht.2 ((mul_le_of_le_one_right he.1 hs.2).trans he.2)⟩,
      (norm_add_le z.2 (s • v)).trans (add_le_add hx ?_)⟩
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hv

/-- Before a flight, the inner testing region is contained in the larger cutoff region. -/
theorem region_mono {U' R' : ℝ} (hu : U ≤ U') (hr : R ≤ R') :
    region U R ⊆ region U' R' := by
  intro z hz
  exact mem_region.mpr ⟨Icc_subset_Icc_right hu (mem_region.mp hz).1,
    (mem_region.mp hz).2.trans hr⟩

private theorem change_bound (he : e ∈ Icc 0 E) (hs : s ∈ Icc 0 1) (hψ : Window ψ V C)
    {p : ST × Vel} (hz : p.1 ∈ region U V) (hv : ‖p.2‖ ≤ V) :
    let f := cut (U + E) V ψ G
    |f (p.1 + travel e s p.2, p.2) - f p| ≤ C * |change e s G p| := by
  have h' := region_mono (le_add_of_nonneg_right (he.1.trans he.2))
    (le_add_of_nonneg_right ((norm_nonneg _).trans hv)) hz
  dsimp only
  rw [cut_eq (travel_mem he hs hz hv) hv, show cut (U + E) V ψ G p =
      ψ p.2 * G p.1.1 p.1.2 p.2 from cut_eq h' hv,
    ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hψ.bound _) (abs_nonneg _)

/-- The sampling error for the localized density is controlled by the original flight estimate. -/
theorem localized_error (he : e ∈ Icc 0 E) (hs : s ∈ Icc 0 1)
    (hψ : Window ψ V C) (hG : Mild.Joint (Ici 0) G)
    (hf : Packet (volume.prod (BV V)) D (cut (U + E) V ψ G))
    (hw : Packet volume (1 + 1) w) (hk : ∀ z ∉ region U V, w z = 0) :
    let f := cut (U + E) V ψ G
    sample e V w f 0 ≤ sample e V w f s +
      2 * (C * ∫ p, |change e s G p| ∂phaseBox U V) := by
  let f := cut (U + E) V ψ G
  let H := fun p : ST × Vel => |f (p.1 + travel e s p.2, p.2) - f p|
  have hm : Measurable H := ((hf.measurable.comp
    (show Measurable (fun p : ST × Vel => (p.1 + travel e s p.2, p.2)) by
      unfold travel; fun_prop)).sub hf.measurable).norm
  have hb : ∀ᵐ p ∂phaseBox U V, H p ≤ C * |change e s G p| := by
    rw [phaseBox, box_eq, BV, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((region_compact U V).measurableSet.prod (measurableSet_closedBall
        (x := (0 : Vel)) (ε := V)))] with p hp
    exact change_bound he hs hψ hp.1 (by simpa using hp.2)
  have hi := (change_integrable hG he.1 hs.1 U V).const_mul C
  have hi' : Integrable H (phaseBox U V) := hi.mono' hm.aestronglyMeasurable
    (hb.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ H p from abs_nonneg _)]
      exact hp)
  dsimp only
  have hl := hw.flight_error hk hf e s
  rw [one_add_one_eq_two] at hl
  refine hl.trans ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) _
  rw [← integral_const_mul]
  exact integral_mono_ae hi' hi hb

/-- A small forward translation stays in the testing region. -/
theorem shift_mem (he : e ∈ Icc 0 E) {a : ST} (ha : 0 ≤ a.1) (ha' : ‖a‖ ≤ 1)
    (hV : R + 1 ≤ V) {z : ST} (hz : z ∈ region U R) :
    z + scale e a ∈ region (U + E) V := by
  obtain ⟨ht, hx⟩ := mem_region.mp hz
  rw [Prod.norm_def, max_le_iff] at ha'
  have ha₁ := (le_abs_self _).trans ((Real.norm_eq_abs a.1).ge.trans ha'.1)
  exact mem_region.mpr ⟨⟨add_nonneg ht.1 (mul_nonneg he.1 ha),
      add_le_add ht.2 ((mul_le_of_le_one_right he.1 ha₁).trans he.2)⟩,
    (norm_add_le z.2 a.2).trans ((add_le_add hx ha'.2).trans hV)⟩

/-- The translated test difference vanishes off the enlarged box. -/
theorem test_support (he : e ∈ Icc 0 E) {a : ST} (ha : 0 ≤ a.1) (ha' : ‖a‖ ≤ 1)
    (hV : R + 1 ≤ V) (hk : ∀ z ∉ region U R, w z = 0) :
    ∀ z ∉ region (U + E) V, testDiff e a w z = 0 := by
  intro z hz
  have h₁ : z ∉ region U R := fun h =>
    hz (region_mono (le_add_of_nonneg_right (he.1.trans he.2)) ((le_add_of_nonneg_right zero_le_one).trans hV) h)
  have h₂ : z - scale e a ∉ region U R := by
    intro h
    apply hz
    simpa only [sub_add_cancel] using shift_mem he ha ha' hV h
  rw [testDiff, hk _ h₂, hk _ h₁, sub_zero]

end BoltzmannBlowup.Fluid.Averaging
