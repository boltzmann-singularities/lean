module

public import BoltzmannBlowup.Fluid.Averaging.Variation

/-!
# Local L¹ source control implies short-flight control

In Remark 4 (`sec:conclude`), the normalizations of the capped
solutions have a common local integral bound on their transport
sources. The change over a short flight therefore has integral of
order the flight length. We allow a sequence of time scales here.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Averaging

variable {U R ε E s : ℝ} {F G : Gas}

/-- Product of the testing region with a closed velocity ball. -/
def domain (U R : ℝ) : Set (ST × Vel) := region U R ×ˢ closedBall (0 : Vel) R

/-- Compact boxes on the nonnegative time slab. -/
theorem domain_compact (U R : ℝ) : IsCompact (domain U R) :=
  (region_compact U R).prod (isCompact_closedBall _ _)

/-- The compact phase measure is restricted volume. -/
theorem phaseBox_eq (U R : ℝ) : phaseBox U R = volume.restrict (domain U R) := by
  rw [domain]
  conv_rhs => rw [Measure.volume_eq_prod]
  rw [phaseBox, box_eq, BV, Measure.prod_restrict]

/-- The same density with space-time and velocity as factors. -/
def field (G : Gas) (p : ST × Vel) : ℝ := G p.1.1 p.1.2 p.2

/-- A continuous density on the physical slab is integrable on every compact box. -/
theorem field_integrable (hG : Mild.Joint (Ici 0) G) (U R : ℝ) :
    Integrable (field G) (phaseBox U R) := by
  rw [phaseBox_eq]
  refine ContinuousOn.integrableOn_compact (domain_compact U R) ?_
  exact hG.comp (f := fun p : ST × Vel => (p.1.1, p.1.2, p.2)) (by fun_prop)
    (fun _ hp => ⟨(mem_region.mp hp.1).1.1, trivial⟩)

/-- Space-time translation at a velocity-dependent displacement. -/
def move (ε s : ℝ) : ST × Vel ≃ᵐ ST × Vel where
  toFun p := (p.1 + travel ε s p.2, p.2)
  invFun p := (p.1 - travel ε s p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : ST × Vel => (p.1 + travel ε s p.2, p.2))
    unfold travel
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ST × Vel => (p.1 - travel ε s p.2, p.2))
    unfold travel
    fun_prop

/-- The simultaneous time and space translation preserves space-time-velocity volume. -/
theorem move_preserving (ε s : ℝ) : MeasurePreserving (move ε s) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure Vel)).skew_product
    (μc := (volume : Measure ST)) (μd := volume)
    (g := fun v z => z + travel ε s v) (by unfold Function.uncurry travel; fun_prop)
    (.of_forall fun v => (measurePreserving_add_right volume (travel ε s v)).map_eq)
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

/-- Integrate a nonnegative source along displaced trajectories on a slightly larger box. -/
theorem move_bound (hG : Mild.Joint (Ici 0) G)
    (hn : ∀ t ≥ 0, ∀ x v, 0 ≤ G t x v) (he : ε ∈ Icc 0 E) (hs : s ∈ Icc 0 1)
    (hR : 0 ≤ R) (U : ℝ) :
    (∫ p, field G (move ε s p) ∂phaseBox U R) ≤
      ∫ p, field G p ∂phaseBox (U + E) (R + R) := by
  have hp := (move_preserving ε s).restrict_preimage
    (domain_compact (U + E) (R + R)).measurableSet
  have hi := field_integrable hG (U + E) (R + R)
  rw [phaseBox_eq] at hi
  have hsub : domain U R ⊆ (move ε s) ⁻¹' domain (U + E) (R + R) := by
    intro p h
    have hv : ‖p.2‖ ≤ R := by simpa using h.2
    exact ⟨travel_mem he hs h.1 hv,
      show p.2 ∈ closedBall (0 : Vel) (R + R) by
        simpa using hv.trans (le_add_of_nonneg_right hR)⟩
  rw [phaseBox_eq, phaseBox_eq, ← hp.integral_comp' (field G)]
  refine integral_mono_measure (Measure.restrict_mono hsub le_rfl) ?_
    (hp.integrable_comp_of_integrable hi)
  filter_upwards [ae_restrict_mem ((move ε s).measurable
    (domain_compact (U + E) (R + R)).measurableSet)] with p h
  exact hn _ (mem_region.mp h.1).1.1 _ _

/-- A pointwise bound on the integral change yields a uniform local L¹ estimate. -/
theorem transport_estimate (hF : Mild.Joint (Ici 0) F) (hG : Mild.Joint (Ici 0) G)
    (hn : ∀ t ≥ 0, ∀ x v, 0 ≤ G t x v) (he : ε ∈ Icc 0 E) (hs : s ∈ Icc 0 1)
    (hc : ∀ p : ST × Vel, 0 ≤ p.1.1 →
      |change ε s F p| ≤ ∫ r, field G (move ε r p) ∂times s)
    (hR : 0 ≤ R) (U : ℝ) :
    (∫ p, |change ε s F p| ∂phaseBox U R) ≤
      s * ∫ p, field G p ∂phaseBox (U + E) (R + R) := by
  let L := fun p : (ST × Vel) × ℝ => field G (move ε p.2 p.1)
  have hi : Integrable L ((phaseBox U R).prod (times s)) := by
    rw [phaseBox_eq, times, Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact ((domain_compact U R).prod isCompact_Icc) ?_
    exact hG.comp (f := fun p : (ST × Vel) × ℝ =>
      (p.1.1.1 + ε * p.2, p.1.1.2 + p.2 • p.1.2, p.1.2)) (by fun_prop) (fun p hp =>
      ⟨add_nonneg (mem_region.mp hp.1.1).1.1 (mul_nonneg he.1 hp.2.1), trivial⟩)
  have le := integral_mono_ae (change_integrable hF he.1 hs.1 U R) hi.integral_prod_left (by
    rw [phaseBox_eq]
    filter_upwards [ae_restrict_mem (domain_compact U R).measurableSet] with p hp
    exact hc p (mem_region.mp hp.1).1.1)
  refine le.trans ?_
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const
    (∫ p, field G p ∂phaseBox (U + E) (R + R))) ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact move_bound hG hn he (Icc_subset_Icc_right hs.2 hr) hR U
  rw [integral_const, smul_eq_mul, times, measureReal_restrict_apply_univ,
    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1), sub_zero]

/-- A uniform local source bound suffices to apply the velocity averaging principle. -/
theorem FlightFamily.of_source {e : ℕ → ℝ} {F H : ℕ → Gas}
    (he : ∃ E > (0 : ℝ), ∀ n, e n ∈ Icc 0 E)
    (hf : ∀ n, Mild.Joint (Ici 0) (F n))
    (hb : ∀ U R : ℝ, 0 < U → 0 < R → ∃ B > (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 U,
      ∀ x v, ‖x‖ ≤ R → ‖v‖ ≤ R → |F n t x v| ≤ B)
    (hh : ∀ n, Mild.Joint (Ici 0) (H n))
    (hn : ∀ n, ∀ t ≥ 0, ∀ x v, 0 ≤ H n t x v)
    (hL : ∀ U R : ℝ, 0 < U → 0 < R → ∃ L > (0 : ℝ), ∀ n,
      (∫ p, field (H n) p ∂phaseBox U R) ≤ L)
    (hc : ∀ n, ∀ s ≥ (0 : ℝ), ∀ p : ST × Vel, 0 ≤ p.1.1 →
      |change (e n) s (F n) p| ≤ ∫ r, field (H n) (move (e n) r p) ∂times s) :
    FlightFamily e F := by
  refine ⟨he, hf, hb, ?_⟩
  obtain ⟨E, hE, he⟩ := he
  intro U R δ hU hR hδ
  obtain ⟨L, hL', hl⟩ := hL (U + E) (R + R) (by positivity) (by positivity)
  filter_upwards [Icc_mem_nhdsGE zero_lt_one, Icc_mem_nhdsGE (div_pos hδ hL')] with s hs hs' n
  exact (transport_estimate (hf n) (hh n) (hn n) (he n) hs (hc n s hs.1) hR.le U).trans
    ((mul_le_mul_of_nonneg_left (hl n) hs.1).trans ((le_div_iff₀ hL').mp hs'.2))

end BoltzmannBlowup.Fluid.Averaging
