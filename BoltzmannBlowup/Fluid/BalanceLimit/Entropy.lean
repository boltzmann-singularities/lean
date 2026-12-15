module

public import BoltzmannBlowup.Fluid.BalanceLimit.AE
public import BoltzmannBlowup.Fluid.BalanceLimit.Budget
public import BoltzmannBlowup.Fluid.BalanceLimit.Restrict

/-!
# Uniform entropy bounds on time slices and space-time

In Remark 4 (`sec:conclude`) the entire entropy controls the tests and
their transport derivatives. For the normalised source we also use the
spatial density of entropy, lifted to compact phase sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {ε H U t : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

/-- A uniform bound at each time gives an integrated bound on each
finite interval. -/
theorem time_budget {E : ℕ → ℝ → X → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (Function.uncurry (E i)) ((volume.restrict (Icc 0 U)).prod μ))
    (hn : ∀ i t, 0 ≤ t → ∀ x, 0 ≤ E i t x)
    (hi : ∀ i t, 0 ≤ t → Integrable (E i t) μ)
    (hb : ∀ i t, 0 ≤ t → (∫ x, E i t x ∂μ) ≤ H) :
    Budget ((volume.restrict (Icc 0 U)).prod μ) (fun i => Function.uncurry (E i)) := by
  let ν := volume.restrict (Icc 0 U)
  have htime : ∀ᵐ s ∂ν, 0 ≤ s := (ae_restrict_mem measurableSet_Icc).mono fun _ h => h.1
  have hbound (i) : ∀ᵐ s ∂ν, ∫ x, ‖E i s x‖ ∂μ ≤ H := by
    filter_upwards [htime] with s hs
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn i s hs _)]
    exact hb i s hs
  have hint (i) : Integrable (Function.uncurry (E i)) (ν.prod μ) := by
    refine (integrable_prod_iff (hm i)).mpr ⟨htime.mono fun s hs => hi i s hs,?_⟩
    have hme := (hm i).norm.integral_prod_right'
    refine (integrable_const H).mono' hme ?_
    filter_upwards [hbound i] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hs
  refine ⟨fun i => (Measure.quasiMeasurePreserving_fst.ae htime).mono fun _ hp =>
    hn i _ hp _, hint, |∫ _ : ℝ, H ∂ν| + 1,by positivity,fun i => ?_⟩
  rw [integral_prod _ (hint i)]
  refine (integral_mono_ae (hint i).integral_prod_left (integrable_const H)
    (htime.mono fun s hs => hb i s hs)).trans ?_
  exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

/-- Entropy integrand at one time and phase point. -/
def density (F : Gas) (t : ℝ) (z : Phase) := entropyTerm z.2 (F t z.1 z.2)

/-- Spatial density obtained by integrating the entropy in velocity. -/
def column (F : Gas) (t : ℝ) (x : Vel) := ∫ v, density F t (x,v)

/-- The entropy integrand is measurable on the phase-time slab. -/
theorem density_measurable {G : Gas} (h : Moments.Joint G) :
    Measurable (Function.uncurry (density G)) := by
  have hm : Measurable (fun z : ℝ × Phase => M z.2.2) := continuous_M.measurable.comp measurable_snd.snd
  have hg := h.eval (α := ℝ × Phase) measurable_fst measurable_snd.fst measurable_snd.snd
  unfold Function.uncurry density entropyTerm
  fun_prop

/-- Uniform control of the entropy integrand before time integration. -/
theorem density_budget (ha : Approximation ε f a F) (ht : 0 ≤ t) :
    Budget (volume.prod volume) (fun i => density (F i) t) :=
  ⟨fun i => ae_of_all _ fun _ => Moments.entropyTerm_nonneg _ ((ha.solution i).positive _ ht _ _),
    fun i => (ha.slice i ht).integrable, |entropy f|+1,by positivity,fun i =>
      (ha.slice i ht).le.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

/-- Uniform control after time integration. -/
theorem slab_budget (ha : Approximation ε f a F) (hU : 0 ≤ U) :
    Budget (Renormalized.slab 0 U) (fun i => Function.uncurry (density (F i))) := by
  refine time_budget (H := entropy f) ?_ (fun i t ht _ =>
    Moments.entropyTerm_nonneg _ ((ha.solution i).positive t ht _ _))
    (fun i _ ht => (ha.slice i ht).integrable) (fun i _ ht => (ha.slice i ht).le)
  intro i
  refine (density_measurable (extended ha hU i)).aestronglyMeasurable.congr ?_
  filter_upwards [slab_time U] with p hp
  simp only [Function.uncurry,density,Moments.extend_eq _ hp]

private theorem column_budget_lift (ha : Approximation ε f a F) (hU : 0 ≤ U)
    (ν : Measure Vel) [IsFiniteMeasure ν] :
    Budget ((volume.restrict (Icc 0 U)).prod (volume.prod ν))
      (fun i p => column (F i) p.1 p.2.1) := by
  refine time_budget (E := fun i t (z : Phase) => column (F i) t z.1) (H := ν.real univ * entropy f)
    ?_ ?_ ?_ ?_
  · intro i
    have hm := density_measurable (extended ha hU i)
    have he : Measurable (fun z : (ℝ × Phase) × Vel => (z.1.1,z.1.2.1,z.2)) := by fun_prop
    have hme : Measurable (fun z : ℝ × Phase => column (Moments.extend U (F i)) z.1 z.2.1) :=
      (hm.comp he).stronglyMeasurable.integral_prod_right'.measurable
    refine hme.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    simp only [Function.uncurry,column,density,Moments.extend_eq _ hz]
  · exact fun i _ ht _ => integral_nonneg fun _ =>
      Moments.entropyTerm_nonneg _ ((ha.solution i).positive _ ht _ _)
  · exact fun i _ ht => (ha.slice i ht).integrable.integral_prod_left.comp_fst ν
  · intro i s hs
    have hi := (ha.slice i hs).integrable
    have he : (∫ x, column (F i) s x) = entropy (F i s) := (integral_prod _ hi).symm
    have hcol : Integrable (column (F i) s) := hi.integral_prod_left
    rw [integral_prod _ (hcol.comp_fst ν)]
    simp only [integral_const, smul_eq_mul, integral_const_mul,he]
    exact mul_le_mul_of_nonneg_left (ha.slice i hs).le (measureReal_nonneg)

/-- The lifted spatial entropy has a uniform integral over each compact
phase set, since the velocity projection has finite measure. -/
theorem column_budget (ha : Approximation ε f a F) (hU : 0 ≤ U) {K : Set Phase}
    (hK : IsCompact K) : Budget (localSlab U K) (fun i p => column (F i) p.1 p.2.1) := by
  let V := Prod.snd '' K
  have hV : IsCompact V := hK.image continuous_snd
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hV.measure_lt_top.ne
  refine (column_budget_lift ha hU (volume.restrict V)).mono (Measure.prod_mono le_rfl ?_)
  rw [prod_restrict_right]
  exact Measure.restrict_mono (show K ⊆ univ ×ˢ V from fun z hz => ⟨trivial,⟨z,hz,rfl⟩⟩) le_rfl

end BoltzmannBlowup.Fluid.Global.Passage
