module

public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds
public import BoltzmannBlowup.Fluid.LerayEntropy.Density

/-!
# Preparing the square-root fluctuations for averaging

Remark 4 of `sec:conclude`. The entropy bound controls the L² norm
after zero extension in time. The extension allows changes of variables
on the whole space without any assumptions at negative times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy

variable {e : ℕ → ℝ} {F : ℕ → Gas} {G H : Gas} {C U : ℝ}

/-- Extend the physical fluctuation by zero and estimate on full Euclidean space. -/
theorem restrictTime_bound (hm : Measurable (flatten G)) (he : ∀ t ∈ Icc 0 U, G t = H t)
    (hi : MemLp (flatten H) 2 (window volume U))
    (hb : (∫ z, flatten H z ^ 2 ∂window volume U) ≤ C) :
    SquareBound volume (restrictTime U H) C := by
  let K := {p : ST × Vel | p.1.1 ∈ Icc 0 U}
  have hk : MeasurableSet K := measurable_fst.fst measurableSet_Icc
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) (volume : Measure Vel)
  have hμ : (volume : Measure (ST × Vel)).restrict K =
      ((volume.restrict (Icc 0 U)).prod volume).prod volume := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod ST Vel, Measure.volume_eq_prod ℝ Vel]
    congr 1
    ext p
    simp [K]
  have hi' : IntegrableOn (fun p => field H p ^ 2) K := by
    rw [IntegrableOn, hμ]
    exact hp.integrable_comp_of_integrable hi.integrable_sq
  have hm' : Measurable (field G) :=
    hm.comp (show Measurable (fun p : ST × Vel => (p.1.1,p.1.2,p.2)) by fun_prop)
  have eq : restrictTime U H = K.indicator (field G) := by
    funext p
    by_cases hh : p ∈ K
    · change K.indicator (field H) p = _
      rw [indicator_of_mem hh, indicator_of_mem hh, field, field, he _ hh]
    exact (indicator_of_notMem hh _).trans (indicator_of_notMem hh _).symm
  refine .of_le (by rw [eq]; exact hm'.indicator hk) (hi'.integrable_indicator hk)
    (.of_forall fun p => ?_) ?_
  · by_cases hh : p ∈ K
    · exact le_of_eq (by rw [indicator_of_mem hh]; exact congrArg (· ^ 2) (indicator_of_mem hh _))
    rw [indicator_of_notMem hh]
    exact le_of_eq (by rw [show restrictTime U H p = 0 from indicator_of_notMem hh _, zero_pow
      (by decide : 2 ≠ 0)])
  rw [integral_indicator hk, hμ]
  exact (hp.integral_comp' (fun p => flatten H p ^ 2)).le.trans hb

/-- Short-flight continuity is the only additional input needed to apply
spatial averaging to a sequence satisfying the initial entropy estimate. -/
theorem of_fluct (h : LerayEntropy.Family e F C)
    (hs : Short e (fun i => fluct (e i) (F i))) :
    Family e (fun i => fluct (e i) (F i)) := by
  obtain ⟨E, he⟩ := h.small.bddAbove_range
  refine ⟨⟨max E 1, lt_max_of_lt_right zero_lt_one, fun i =>
    ⟨(h.positive i).le, (he (mem_range_self i)).trans (le_max_left _ _)⟩⟩, ?_, hs⟩
  intro U hU
  have hc := h.nonneg
  refine ⟨U * C + 1, by positivity, fun i => ?_⟩
  obtain ⟨G, hm, heq⟩ := (h.solution i U hU.le).joint
  have hm' : Measurable (flatten (fluct (e i) G)) :=
    (hm.sqrt.sub (continuous_sqrtM.measurable.comp measurable_snd.snd)).div_const _
  obtain ⟨hi, hb⟩ := h.fluct_window i hU.le
  exact (restrictTime_bound (G := fluct (e i) G) (H := fluct (e i) (F i)) hm' (fun t ht => by
    funext x v; unfold fluct; rw [heq t ht]) hi hb).widen
    (le_add_of_nonneg_right zero_le_one)

end BoltzmannBlowup.Fluid.LerayAveraging
