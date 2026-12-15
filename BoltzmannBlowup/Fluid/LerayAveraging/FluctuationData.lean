module

public import BoltzmannBlowup.Fluid.LerayAveraging.Velocity
public import BoltzmannBlowup.Fluid.LerayAveraging.Fluctuation
public import BoltzmannBlowup.Fluid.LerayFlight.Main

/-!
# The velocity data furnished by entropy and averaging

Remark 4 of `sec:conclude`. Project the sequence of square-root
fluctuations against the three momentum modes and pass to the given
weak limit. The short-flight estimate and the L² averaging argument
supply uniform spatial continuity on every compact box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C U : ℝ}

/-- Time restriction commutes with the momentum projection. -/
theorem trim_velocity (U : ℝ) (H : Gas) (i : Fin 3) :
    trim U (velocity H) i = moment U (fun v : Vel => 2 * sqrtM v * v i) H := by
  funext z
  by_cases ht : z.1 ∈ Icc 0 U
  · rw [trim_eq _ _ ht, moment_eq ht, velocity_apply, momentum, Averaging.average]
    exact integral_congr_ae (.of_forall fun v => by ring)
  have h₁ : trim U (velocity H) i z = 0 := indicator_of_notMem
    (s := {q : ST | q.1 ∈ Icc 0 U}) ht _
  have h₂ (v : Vel) : restrictTime U H (z,v) = 0 := indicator_of_notMem
    (s := {q : ST × Vel | q.1.1 ∈ Icc 0 U}) ht _
  simp only [h₁, moment, h₂, mul_zero, integral_zero]

/-- The velocity tests have squared norm four. -/
theorem velocity_mode (i : Fin 3) :
    SquareBound volume (fun v : Vel => 2 * sqrtM v * v i) 4 := by
  refine ⟨((continuous_sqrtM.const_mul 2).mul
    (show Continuous (fun v : Vel => v i) by fun_prop)).measurable,
    (momentum_mem i).integrable_sq, ?_⟩
  simp only [sq, momentum_gram, delta, ↓reduceIte, mul_one, le_refl]

/-- The restricted velocity agrees with the physical component almost everywhere
for the measure on the time slab. -/
theorem trim_ae (U : ℝ) (v : Field) (i : Fin 3) :
    trim U v i =ᵐ[slab U] fieldComponent v i :=
  (ae_time U).mono fun _ ht => trim_eq v i ht

/-- The macroscopic sequence satisfies all the compactness hypotheses except
the static acoustic estimates. -/
theorem velocity_data (hc : Convergence e F h q) (hF : LerayEntropy.Family e F C)
    (hU : 0 < U) :
    VelocityData U (fun n => velocity (fluct (e n) (F n))) (velocity h) := by
  have hg := of_fluct hF hF.short
  refine ⟨hU, ?_, ?_, fun i => (hc.velocity_weak hU.le i).congr
    (fun n => trim_ae U _ i) (trim_ae U _ i), ?_⟩
  · obtain ⟨A,hA,ha⟩ := hg.energy U hU
    refine ⟨4*A, by positivity, fun n i => ?_⟩
    rw [trim_velocity]
    exact moment_bound (ha n) (by norm_num : (0:ℝ) < 4) (velocity_mode i)
  · intro i
    have hl := (hc.velocity_weak hU.le i).limit
    rw [slab_eq] at hl
    have hm : Measurable (fieldComponent (velocity h) i) :=
      (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).continuous.measurable.comp hc.velocity_meas
    have hk : MeasurableSet {z : ST | z.1 ∈ Icc 0 U} := measurable_fst measurableSet_Icc
    have hi := (memLp_indicator_iff_restrict hk.nullMeasurableSet).mpr hl
    exact ⟨_, .of_int (hm.indicator hk) hi.integrable_sq⟩
  · intro i R δ hR hδ
    filter_upwards [hg.spatial (momentum_mem i) U R δ hU hR hδ] with y hy n
    rw [trim_velocity, integral_congr_ae (shift_moment_eq U R _ _ y)]
    exact (hy n).2

end BoltzmannBlowup.Fluid.LerayAveraging
