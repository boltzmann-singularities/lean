module

public import BoltzmannBlowup.Fluid.LerayMicro.Factors

/-!
# A square bound for the factor paired with the collision rate

For the conservation defect of Remark 4 (`sec:conclude`) each error
is a tensor in the two incoming velocities. The three cutoff errors
cost Gaussian moments. The other terms use the microscopic error at
each velocity and the mixed cost.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- Factor left over after subtracting the Maxwellian and the two
projected linear terms in the incoming velocities. -/
def error (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (p : LerayEntropy.Pair) :=
  let H := fluct ε F z.1 z.2
  let v := p.1
  let w := p.2.1
  ((ε⁻¹ * (lost W ε v * sqrtM v) * sqrtM w +
      lost W ε v * Spectral.P H v * sqrtM w) +
    (lost W ε v * sqrtM v * Spectral.P H w +
      cutoff ε v * remainder W ε F z v * sqrtM w)) +
  (cutoff ε v * (W v * sqrtM v) * residual (fluct ε F) z.1 z.2 w +
    cutoff ε v * (ε * W v * first ε F z.1 z.2 v) * H w)

/-- Integrated square majorant at one space-time point. -/
def budget (K : ℝ) (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) :=
  let H := fluct ε F
  8 * ((ε^2 * (∫ v, tail W v) + (ε^4 * (∫ v, tailModes W v)) * density H z) +
      ((ε^4 * (∫ v, tail W v)) * density H z + (∫ v, remainder W ε F z v ^ 2))) +
  4 * ((∫ v, weight W v) * density (residual H) z + K * mixed W ε H z)

variable {W : Vel → ℝ} {ε K : ℝ} {F : Gas} {z : ST}

/-- The Gaussian square root has unit square integral. -/
theorem unit_root : SquareBound volume sqrtM 1 := by
  refine ⟨continuous_sqrtM.measurable,Expansion.memLp_sqrtM.integrable_sq,?_⟩
  simp only [sqrtM_sq,integral_M,le_refl]

/-- Square bound for the observed Maxwellian square root. -/
theorem observed_root (hw : Function.HasTemperateGrowth W) :
    SquareBound volume (fun v => W v * sqrtM v) (∫ v, weight W v) := by
  refine ⟨hw.1.continuous.measurable.mul continuous_sqrtM.measurable,?_,?_⟩
  · simp only [mul_pow,sqrtM_sq]
    exact weight_int hw
  · simp only [mul_pow,sqrtM_sq]
    exact le_rfl

/-- Measurability of the square-root fluctuation on a physical fibre. -/
theorem fluct_meas (h : Leading.Fiber ε F z.1 z.2) :
    Measurable (fluct ε F z.1 z.2) :=
  (h.meas.sqrt.sub continuous_sqrtM.measurable).div_const _

/-- On each physical fibre the observed difference is measurable. -/
theorem remainder_meas (hw : Function.HasTemperateGrowth W)
    (h : Leading.Fiber ε F z.1 z.2) :
    Measurable (remainder W ε F z) := by
  have hm : Measurable (first ε F z.1 z.2) :=
    (continuous_sqrtM.measurable.mul
      (linearised.meas.comp (h.meas.div continuous_M.measurable))).div_const _
  exact hw.1.continuous.measurable.mul
    (hm.sub ((Spectral.P_continuous _).measurable.const_mul 1))

/-- The cutoff error of the equilibrium term retains two powers of
the scale after division by ε and squaring. -/
theorem lost_div (hw : Function.HasTemperateGrowth W) (hε : 0 < ε) :
    SquareBound volume (fun v => ε⁻¹ * (lost W ε v * sqrtM v))
      (ε^2 * ∫ v, tail W v) := by
  refine ((lost_root hw hε).scale ε⁻¹).widen (le_of_eq ?_)
  field_simp

/-- The pair error has an explicit square bound depending only on
quantities which decay in space-time integral. -/
theorem error_bound (hw : Function.HasTemperateGrowth W)
    (h : Leading.Fiber ε F z.1 z.2)
    (hd : ∀ s ≥ 0, observable s ^ 2 ≤ K * min 1 ((Real.sqrt s - 1)^2))
    (hi : Integrable (fun v => remainder W ε F z v ^ 2)) :
    SquareBound collisionVolume (error W ε F z) (budget K W ε F z) := by
  let H := fluct ε F z.1 z.2
  have hp : SquareBound volume (Spectral.P H) (density (fluct ε F) z) :=
    ⟨(Spectral.P_continuous H).measurable,(Spectral.P_memLp H).integrable_sq,
      Spectral.P_contraction h.phase⟩
  have ha := (lost_div hw h.pos).tensor unit_root
  have hb := (lost_projection hw h.pos h.phase).tensor unit_root
  have hc := (lost_root hw h.pos).tensor hp
  have he := (cutoff_contraction (SquareBound.of_int (remainder_meas hw h) hi) ε).tensor unit_root
  have hm := fluct_meas h
  have hf := (cutoff_contraction (observed_root hw) ε).tensor
    (SquareBound.of_int (hm.sub hp.meas) (h.phase.sub hp.memLp).integrable_sq)
  have hg := (cut_first hw h hd).tensor (SquareBound.of_int hm h.phase.integrable_sq)
  have hh := (((ha.add hb).add (hc.add he)).add (hf.add hg)).comp before_preserving
  refine hh.widen (le_of_eq ?_)
  simp only [budget,density,mixed,residual,Pi.sub_apply,H]
  ring

end BoltzmannBlowup.Fluid.LerayMicro.Source
