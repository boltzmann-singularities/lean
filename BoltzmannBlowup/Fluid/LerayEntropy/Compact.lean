module

public import BoltzmannBlowup.Fluid.LerayEntropy.Damping
public import BoltzmannBlowup.Fluid.LerayEntropy.Production
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Simultaneous extraction of square-root fluctuation and production

In Remark 4, `sec:conclude`, `Family.compact` supplies a single
subsequence whose square-root fluctuation and collision rate converge
weakly on all finite time intervals. The limits are represented by
measurable functions on the full phase and collision spaces.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {C U : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas}

/-- Weak compactness on every time window, from a common time-weighted bound. -/
theorem weak_windows [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    {f : ℕ → Space X → ℝ}
    (h : ∀ n, MemLp (damp (f n)) 2 (full μ) ∧
      (∫ z, damp (f n) z ^ 2 ∂full μ) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℝ → Vel → X → ℝ, Measurable (flatten g) ∧
      ∀ U : ℝ, Weak (window μ U) (f ∘ σ) (flatten g) := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : MeasureTheory.IsSeparable (full μ) :=
    instIsSeparableOfCountablyGeneratedOfSFinite _
  obtain ⟨σ,hσ,g,hg,hw,_⟩ := weak_compact (μ := full μ)
    (f := fun n => damp (f n)) (fun n => (h n).1) (fun n => (h n).2)
  have hm : Measurable (@restore X) := by unfold restore; fun_prop
  exact ⟨σ,hσ,fun t x v => restore (t,x,v) * g (t,x,v),hm.mul hg,
    fun U => Weak.undamp (u := f ∘ σ) hw U⟩

/-- Integration of the time weight over any positive interval costs at most one. -/
theorem integrated_weight (U : ℝ) : (∫ s in Icc 0 U, Real.exp (-s)) ≤ 1 := by
  have hi : IntegrableOn (fun s => Real.exp (-s)) (Ici (0:ℝ)) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integrableOn_exp_neg_Ioi _
  refine (setIntegral_mono_set hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall fun _ h => (Icc_subset_Ici_self h))).trans ?_
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,integral_exp_neg_Ioi_zero]

/-- The density estimate controls the time-weighted square on the whole half-line. -/
theorem Family.damp_fluct (h : Family e F C) (n : ℕ) :
    MemLp (damp (flatten (fluct (e n) (F n)))) 2 (full volume) ∧
      (∫ z, damp (flatten (fluct (e n) (F n))) z ^ 2 ∂full volume) ≤ C := by
  refine damp_bound (fun U hU => ?_)
  have hw : Measurable (@weight Vel) := by unfold weight; fun_prop
  have hm := hw.aestronglyMeasurable.mul (fluct_meas (h.solution n U hU))
  have hi : IntegrableOn (fun t => Real.exp (-t) * C) (Icc (0:ℝ) U) :=
    (show Continuous (fun t : ℝ => Real.exp (-t) * C) by fun_prop).continuousOn.integrableOn_Icc
  have he := Moments.integrate_bounds
    (u := fun z => (weight z * flatten (fluct (e n) (F n)) z)^2)
    (hm.aemeasurable.pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _) hi
  have hb := he (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hh := (h.fluct_slice n ht.1).scale (Real.exp (-t/2))
    have he' : Real.exp (-t/2)^2 = Real.exp (-t) := by
      rw [sq,← Real.exp_add,add_halves]
    rw [he'] at hh
    exact ⟨hh.int,hh.le⟩)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hb.1,hb.2.trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_of_le_one_left h.nonneg (integrated_weight U)

/-- The rate bound, already uniform in time horizon, persists under damping. -/
theorem Family.damp_rate (h : Family e F C) (n : ℕ) :
    MemLp (damp (flatten (rate (e n) (F n)))) 2 (full collisionVolume) ∧
      (∫ z, damp (flatten (rate (e n) (F n))) z ^ 2 ∂full collisionVolume) ≤ C := by
  refine damp_bound (fun U hU => ?_)
  have hw : Measurable (@weight Pair) := by unfold weight; fun_prop
  have hb : ∀ᵐ z ∂window collisionVolume U, |weight z| ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    rw [weight,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1) zero_le_two
  obtain ⟨hi,he⟩ := h.rate_window n hU
  have hm := memLp_bdd_mul hi hw hb
  refine ⟨hm,(integral_mono_ae hm.integrable_sq hi.integrable_sq ?_).trans he⟩
  filter_upwards [hb] with z hz
  rw [mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,one_pow] at hh
  exact mul_le_of_le_one_left (sq_nonneg _) hh

/-- Weak compactness of both square-root unknowns on one subsequence. -/
theorem Family.compact (h : Family e F C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ h q, Convergence (e ∘ σ) (F ∘ σ) h q := by
  obtain ⟨σ,hσ,g,hg,hw⟩ := weak_windows (μ := volume)
    (f := fun i => flatten (fluct (e i) (F i))) h.damp_fluct
  obtain ⟨τ,hτ,q,hq,hv⟩ := weak_windows (μ := collisionVolume)
    (f := fun i => flatten (rate (e (σ i)) (F (σ i)))) (fun i => h.damp_rate (σ i))
  exact ⟨σ ∘ τ,hσ.comp hτ,g,q,hg,hq,fun U _ => (hw U).subseq hτ,fun U _ => hv U⟩

/-- The entropy hypotheses remain valid on any subsequence. -/
theorem Family.subseq (h : Family e F C) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Family (e ∘ σ) (F ∘ σ) C :=
  ⟨fun i => h.solution (σ i),h.small.comp hσ.tendsto_atTop,fun i => h.entropy (σ i)⟩

/-- Convergence remains valid on any subsequence. -/
theorem Convergence.subseq {g : Gas} {q : Rate} (h : Convergence e F g q)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : Convergence (e ∘ σ) (F ∘ σ) g q :=
  ⟨h.hmeas,h.qmeas,fun _ hU => (h.phase _ hU).subseq hσ,fun _ hU => (h.pair _ hU).subseq hσ⟩

end BoltzmannBlowup.Fluid.LerayEntropy
