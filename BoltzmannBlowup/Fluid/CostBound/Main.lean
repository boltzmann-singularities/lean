module

public import BoltzmannBlowup.Fluid.CostBound.Tests
public import BoltzmannBlowup.Fluid.Global.Log

/-!
# Compact velocity tests control the logarithmic comparison

For Remark 4 after `sec:conclude`, slices with a large local
budget of entropy and dissipation can be estimated through the
logarithmic source alone. On the remaining slices, the finite
velocity comparison applies. Keeping the coefficient of the budget
arbitrarily small makes the conclusion useful after integration
over space-time boxes.
The main declarations are `costBall_log` and `costBall_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Global

open GainCompact

variable {f g : Vel → ℝ} {η : ℝ}

/-- The absolute logarithmic source is integrable in velocity for
each fixed cap and slice. -/
theorem Slice.logCost_int (hf : Slice f) (a : ℝ) : Integrable (logCost a f) := by
  have he : Q f f = Qplus f f - (fun v => f v * mass f) := funext (Mild.Q_self f)
  have hi : Integrable (Q f f) := by
    rw [he]
    exact (integrable_gain hf.integrable hf.integrable).sub (hf.integrable.mul_const _)
  have hm : Measurable (Q f f) := by
    rw [he]
    exact (measurable_gain hf.meas hf.meas).sub (hf.meas.mul_const _)
  have hc : Measurable (logCost a f) :=
    (measurable_const.mul hm).norm.div (measurable_const.add hf.meas)
  refine (hi.const_mul (Capped.factor a (mass f))).abs.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (logCost_nonneg hf.nonneg _ _)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (hf.nonneg _))

/-- The first alternative in the comparison is bounded by the sum of
the absolute logarithmic sources. -/
theorem costBall_log (V a b : ℝ) (hf : Slice f) (hg : Slice g) :
    costBall V a b f g ≤ logBall V a f + logBall V b g := by
  have hi : Integrable (logCost a f) (Averaging.BV V) := (hf.logCost_int a).integrableOn
  have hj : Integrable (logCost b g) (Averaging.BV V) := (hg.logCost_int b).integrableOn
  exact (integral_mono_of_nonneg (ae_of_all _ (cost_nonneg hf.nonneg hg.nonneg a b))
    (hi.add hj) (ae_of_all _ fun _ => min_le_left _ _)).trans_eq (integral_add' hi hj)

open CostBound

/-- The cost on a velocity ball is bounded by an arbitrarily small
multiple of the local budgets and finitely many differences of bounded
renormalised velocity averages. The same constant supplies the required
lower bound on the two caps. -/
theorem costBall_le (V : ℝ) (hη : 0 < η) :
    ∃ B > (0:ℝ), ∃ (S : Finset (Vel → ℝ)) (C : ℝ), 0 < C ∧
      (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ {a b : ℝ} {f g : Vel → ℝ}, C ≤ a → C ≤ b → Slice f → Slice g →
        costBall V a b f g ≤ η * (budget a f + budget b g + 1) +
          C * ∑ ψ ∈ S, |(∫ v, ψ v * Renormalized.trunc B (f v)) -
            ∫ v, ψ v * Renormalized.trunc B (g v)| := by
  obtain ⟨D,hD,hd⟩ := logBall_le V (half_pos hη)
  let H := 4 * D / η
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨B,hB,S,σ,A,hσ,hA,hS,ht⟩ := low_entropy V hH hη
  let C := max A (2 * D / σ)
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨B,hB,S,C,hC,hS,fun {a b f g} ha hb hf hg => ?_⟩
  let E := ∑ ψ ∈ S, gap B f g ψ
  have hE : 0 ≤ E := Finset.sum_nonneg fun p _ => gap_nonneg B f g p
  have ha' := hC.trans_le ha
  have hb' := hC.trans_le hb
  have hn := hf.budget_nonneg ha'
  have hm := hg.budget_nonneg hb'
  have he := (costBall_log V a b hf hg).trans (add_le_add (hd ha' hf) (hd hb' hg))
  change costBall V a b f g ≤ η * (budget a f + budget b g + 1) + C * E
  have hce := mul_nonneg hC.le hE
  by_cases hu : H ≤ budget a f + budget b g
  · have hu' := (div_le_iff₀ hη).mp hu
    linarith only [he,hu',hη,hce]
  have hsum := (not_le.mp hu).le
  by_cases hx : ∀ ψ ∈ S, gap B f g ψ ≤ σ
  · have h₁ := (hf.entropy_le ha').trans ((le_add_of_nonneg_right hm).trans hsum)
    have h₂ := (hg.entropy_le hb').trans ((le_add_of_nonneg_left hn).trans hsum)
    have h₃ := ht ((le_max_left _ _).trans ha) ((le_max_left _ _).trans hb) hf hg h₁ h₂ hx
    exact h₃.trans ((le_mul_of_one_le_right hη.le
      (le_add_of_nonneg_left (add_nonneg hn hm))).trans (le_add_of_nonneg_right hce))
  push Not at hx
  obtain ⟨ψ,hψ,hbig⟩ := hx
  have hσE : σ ≤ E := hbig.le.trans
    (Finset.single_le_sum (fun p _ => gap_nonneg B f g p) hψ)
  have hde : 2 * D ≤ C * E :=
    ((div_le_iff₀ hσ).mp (show 2 * D / σ ≤ C from le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hσE hC.le)
  linarith only [he,hde,hη,mul_nonneg hη.le (add_nonneg hn hm)]

end BoltzmannBlowup.Fluid.Global
