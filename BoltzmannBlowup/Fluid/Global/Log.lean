module

public import BoltzmannBlowup.Fluid.Global.Velocity
public import BoltzmannBlowup.Fluid.Global.Continuous
public import BoltzmannBlowup.Fluid.Renormalized.Source
public import BoltzmannBlowup.Fluid.Moments.Difference

/-!
# Equiintegrability of the logarithmic comparison

Remark 4 (`sec:conclude`). A small part of the entropy production controls the
collision pairs with a large ratio. For the remaining term only the
local mass is needed, with arbitrary coefficient in front of entropy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Renormalized (partialProduction)
open Metric (closedBall)

variable {δ a : ℝ} {f : Vel → ℝ}

private theorem multiplier_le {z : ℝ} (hz : 0 ≤ z) :
    |(1+z)⁻¹| ≤ 1 / Real.sqrt (1+z) := by
  rw [abs_of_pos (by positivity),← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

/-- Controlling the local source without assuming a uniform velocity bound. -/
theorem logCost_le (hδ : 0 < δ) :
    ∃ D > (0:ℝ), ∀ {a : ℝ} {f : Vel → ℝ}, 0 < a → Slice f → ∀ᵐ v,
      logCost a f v ≤ δ * (Capped.factor a (mass f) * partialProduction f v) +
        D * mass f := by
  obtain ⟨D,hD,hd⟩ := Renormalized.source_bound zero_le_one hδ
  refine ⟨D,hD,fun {a f} ha hf => ?_⟩
  let k := Capped.factor a (mass f)
  have hk : k ∈ Icc 0 1 := ⟨(Capped.factor_pos ha hf.mass_nonneg).le,
    Capped.factor_le ha hf.mass_nonneg⟩
  filter_upwards [Moments.gain_int_ae hf.integrable hf.integrable,
    hf.production.prod_right_ae] with v hq hp
  convert hd hf.positive hf.integrable hq hp hk (multiplier_le (hf.nonneg v)) using 1
  unfold logCost
  rw [mul_right_comm,abs_mul _ (_⁻¹),abs_inv,abs_of_pos (add_pos zero_lt_one (hf.positive v)),
    div_eq_mul_inv]

/-- Integrating the local source over bounded velocity costs at most
a density error proportional to the volume. -/
theorem logBall_density (V : ℝ) (hδ : 0 < δ) :
    ∃ D ≥ (0:ℝ), ∀ {a : ℝ} {f : Vel → ℝ}, 0 < a → Slice f →
      logBall V a f ≤ δ * localDissipation a f + D * mass f := by
  obtain ⟨D,hD,hd⟩ := logCost_le hδ
  let W := closedBall (0:Vel) V
  refine ⟨volume.real W * D, by positivity,fun {a f} ha hf => ?_⟩
  let k := Capped.factor a (mass f)
  have hp : Integrable (partialProduction f) := hf.production.integral_prod_left
  have hn : ∀ᵐ v, 0 ≤ partialProduction f v :=
    (Measure.ae_ae_of_ae_prod (Renormalized.production_ae (.of_forall hf.nonneg))).mono
      fun _ h => integral_nonneg_of_ae h
  have hk : 0 ≤ k := (Capped.factor_pos ha hf.mass_nonneg).le
  have hi := ((hp.const_mul k).const_mul δ)
  have hj : IntegrableOn (fun _ => D * mass f) W :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hi' := hi.integrableOn (s := W)
  refine (integral_mono_of_nonneg (.of_forall (logCost_nonneg hf.nonneg a))
    (hi'.add hj) (ae_restrict_of_ae (hd ha hf))).trans ?_
  rw [integral_add' hi' hj,setIntegral_const,smul_eq_mul,mul_assoc (volume.real W)]
  refine add_le_add ((setIntegral_le_integral hi ?_).trans_eq ?_) le_rfl
  · exact hn.mono fun _ hv => mul_nonneg hδ.le (mul_nonneg hk hv)
  rw [integral_const_mul,integral_const_mul,localDissipation,integral_const_mul,
    integral_prod _ hf.production]
  rfl

/-- The local integrated source grows sublinearly with the budget. -/
theorem logBall_le (V : ℝ) (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ {a : ℝ} {f : Vel → ℝ}, 0 < a → Slice f →
      logBall V a f ≤ δ * budget a f + C := by
  obtain ⟨D,hD,hd⟩ := logBall_density V hδ
  let r := δ / (D+1)
  have hr : 0 < r := by unfold r; positivity
  have he : D*r ≤ δ := by
    have := (div_mul_cancel₀ δ (show D+1 ≠ 0 by positivity))
    change r * (D+1) = δ at this
    linarith
  refine ⟨D * (r * Real.exp r⁻¹) + 1, by positivity, fun {a f} ha hf => ?_⟩
  refine (hd ha hf).trans ?_
  have hb := mul_le_mul_of_nonneg_left (hf.mass_bound hr) hD
  have hx := mul_le_mul_of_nonneg_right he hf.entropy_nonneg
  unfold budget
  linarith

end Global

end BoltzmannBlowup.Fluid
