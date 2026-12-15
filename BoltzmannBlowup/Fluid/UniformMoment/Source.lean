module

public import BoltzmannBlowup.Fluid.UniformMoment.Polar
public import BoltzmannBlowup.Fluid.UniformMoment.Leibniz
public import BoltzmannBlowup.Fluid.UniformMoment.Infinity

/-!
# The differentiated collision estimate in velocity moment norms

This gives the inequality just before `eq:integrated` for the actual
derivative of the collision operator. The two local factors are the
L∞ norms of the absolute mass densities of the fluctuation and of the
spatial derivative. We retain explicit constants for all velocity
orders from zero to two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T t j X Y A B : ℝ} {F : Gas} {i : Fin 3}

/-- Spatial density of the absolute value of a phase function. -/
def absoluteMass (f : Vel → Vel → ℝ) (x : Vel) : ℝ := ∫ v, |f x v|

/-- From pointwise majorants to the exact L∞ norm as a velocity
moment bound at almost every spatial location. -/
theorem absolute_norm {f : Vel → Vel → ℝ} (hf : Bound j f X)
    (ha : ∀ x, VBound 0 (f x) A) :
    MemLp (absoluteMass f) ∞ volume ∧ lpNorm (absoluteMass f) ∞ volume ≤ A ∧
    ∀ᵐ x, VBound 0 (f x) (lpNorm (absoluteMass f) ∞ volume) := by
  have hm : Measurable (absoluteMass f) :=
    hf.measurable.norm.stronglyMeasurable.integral_prod_right'.measurable
  have he (x) : 0 ≤ absoluteMass f x := integral_nonneg fun _ => abs_nonneg _
  have hb : eLpNorm (absoluteMass f) ∞ volume ≤ ENNReal.ofReal A := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (he x)).trans_le ((ha x).mass_abs le_rfl))
  have hl : MemLp (absoluteMass f) ∞ volume := hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hl,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (ha 0).nonneg), ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top hl] with x hx
  rw [Real.norm_of_nonneg (he x)] at hx
  exact VBound.zero (ha x).measurable ((ha x).int le_rfl) hx

/-- Weighted derivative estimate with arbitrary upper bounds on the
undifferentiated and differentiated absolute density. -/
theorem differentiated (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (h₀ : 0 ≤ j) (h₂ : j ≤ 2)
    (hd : Bound j (Pulse.dx F i t) X) (hf : Bound j (F t - equilibrium) Y)
    (ha : ∀ᵐ x, VBound 0 ((F t - equilibrium) x) A)
    (hb : ∀ᵐ x, VBound 0 (Pulse.dx F i t x) B) :
    Bound j (Pulse.dx (Classical.source F) i t) (4 * ((A + 5) * X + B * Y)) := by
  have he : Pulse.dx (Classical.source F) i t =
      fun x v => 2 * collision (Pulse.dx F i t) (F t) x v :=
    funext fun x => funext (dx_source hε h ht i x)
  rw [he]
  refine ((polar hd hb hf ha h₀ h₂).scale 2).widen ?_
  rw [abs_of_pos zero_lt_two]
  exact le_of_eq (by ring)

/-- The form appearing in the paper with exact phase norms and exact
L∞ density norms, specialized to the derivative order 7/4 by taking
`j = 7/4`. -/
theorem differentiated_norm (hε : 0 < ε) (h : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (h₀ : 0 ≤ j) (h₂ : j ≤ 2)
    (hd : Bound j (Pulse.dx F i t) X) (hf : Bound j (F t - equilibrium) Y)
    (ha : ∀ x, VBound 0 ((F t - equilibrium) x) A)
    (hb : ∀ x, VBound 0 (Pulse.dx F i t x) B) :
    Bound j (Pulse.dx (Classical.source F) i t)
      (4 * ((lpNorm (absoluteMass (F t - equilibrium)) ∞ volume + 5) *
        phaseNorm j (Pulse.dx F i t) +
        lpNorm (derivativeMass F i t) ∞ volume * phaseNorm j (F t - equilibrium))) :=
  differentiated hε h ht h₀ h₂ hd.exact_norm hf.exact_norm
    (absolute_norm hf ha).2.2 (absolute_norm hd hb).2.2

end BoltzmannBlowup.Fluid.UniformMoment
