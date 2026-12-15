module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import BoltzmannBlowup.Fluid.Renormalized.Fatou
public import BoltzmannBlowup.Fluid.Global.Approximation

/-!
# Entropy on each time slice of the uncapped limit

For Remark 4, `sec:conclude`, the entropy integrand is continuous
even at zero density. Almost everywhere convergence at every time
therefore suffices for `Approximation.limit_slice`, prior to any
convergence of collision frequencies.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Global

open Renormalized

variable {ε t : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- Continuity at every density, with the continuous extension at zero. -/
theorem entropyTerm_continuous (v : Vel) : Continuous (entropyTerm v) := by
  have he : entropyTerm v = fun x => (x * Real.log x - x * Real.log (M v)) - x + M v := by
    funext x
    by_cases hx : x = 0
    · simp [hx,entropyTerm]
    · rw [entropyTerm,Real.log_div hx (M_pos v).ne',mul_sub]
  rw [he]
  exact ((Real.continuous_mul_log.sub
    (continuous_id.mul continuous_const)).sub continuous_id).add continuous_const

/-- Lower semicontinuity in time-slice convergence with the limiting
entropy integral finite. -/
theorem Approximation.lower_entropy (ha : Approximation ε f a F) (hl : Limit f F G)
    (ht : 0 ≤ t) :
    Integrable (fun z : Phase => entropyTerm z.2 (G t z.1 z.2)) (volume.prod volume) ∧
    Lower (entropy (G t)) (fun n => entropy (F n t)) := by
  let H (n : ℕ) (z : Phase) := entropyTerm z.2 (F n t z.1 z.2)
  let h (z : Phase) := entropyTerm z.2 (G t z.1 z.2)
  have hm : Measurable h := by
    have hg : Measurable (fun z : Phase => G t z.1 z.2) :=
      hl.measurable.comp (f := fun z => (t,z)) (by fun_prop)
    have hM : Measurable (fun z : Phase => M z.2) := continuous_M.measurable.comp measurable_snd
    exact ((hg.mul (hg.div hM).log).sub hg).add hM
  have he : ∀ᵐ z ∂volume.prod volume, ENNReal.ofReal (h z) ≤ lowerValue H z := by
    filter_upwards [hl.slice _ ht] with z hz
    exact (ENNReal.tendsto_ofReal
      (((entropyTerm_continuous z.2).tendsto _).comp hz)).liminf_eq.ge
  have hf := fatou (F := H) (μ := volume.prod volume)
    (fun n => (ha.slice n ht).integrable)
    (fun n => ae_of_all _ fun z => entropy_nonneg _ ((ha.solution n).positive t ht z.1 z.2).le)
    (C := entropy f) (fun n => (ha.slice n ht).le) hm
    (ae_of_all _ fun z => entropy_nonneg _ (hl.nonnegative t ht z.1 z.2)) he
  exact ⟨hf.1,hf.2.1⟩

/-- Uniform entropy control of the limit at every time, including time zero. -/
theorem Approximation.limit_slice (ha : Approximation ε f a F) (hl : Limit f F G)
    (ht : 0 ≤ t) : FiniteEntropy (G t) (entropy f) := by
  obtain ⟨hi,he⟩ := ha.lower_entropy hl ht
  exact ⟨hl.measurable.comp (f := fun z : Phase => (t,z)) (by fun_prop),
    ae_of_all _ fun _ => hl.nonnegative t ht _ _,hi,he.le fun n => (ha.slice n ht).le⟩

end BoltzmannBlowup.Fluid.Global
