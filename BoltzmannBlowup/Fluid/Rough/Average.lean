module

public import BoltzmannBlowup.Fluid.Rough.Kernel
public import Mathlib.Analysis.Convex.Integral

/-!
# The spatial averaging inequality in Lᵖ

For the mollification in `eq:profile`, we use Jensen's inequality
and Fubini for arbitrary representatives of Lᵖ functions. The
estimates apply simultaneously to the field and its gradient columns.

Remark 2 after Theorem 1. Main declaration
`average_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {p : ℝ≥0∞} {f : Vel → Vel}

private theorem lp_power (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    lp p f ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal := by
  have h₀ := (zero_lt_one.trans_le hp).ne'
  rw [lp, real_eLpNorm_eq hf h₀ ht, Real.rpow_inv_rpow
    (integral_nonneg fun _ => by positivity) (ENNReal.toReal_pos h₀ ht).ne']

private theorem jensen (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p weight) :
    ‖∫ z, f z ∂weight‖ ^ p.toReal ≤ ∫ z, ‖f z‖ ^ p.toReal ∂weight := by
  have h₁ : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hc := (Real.continuous_rpow_const (q := p.toReal) ENNReal.toReal_nonneg).continuousOn
    (s := Ici 0)
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _)
    ENNReal.toReal_nonneg).trans ?_
  exact (convexOn_rpow h₁).map_integral_le hc isClosed_Ici
    (ae_of_all _ fun _ => norm_nonneg _) (hf.integrable hp).norm hf.integrable_norm_rpow'

private theorem family_power {F : Vel → Vel → Vel} {B : ℝ}
    (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (hm : AEStronglyMeasurable (Function.uncurry F) (weight.prod volume))
    (hb : ∀ᵐ z ∂weight, MemLp (F z) p volume ∧ lp p (F z) ≤ B) :
    Integrable (fun z : Vel × Vel => ‖F z.1 z.2‖ ^ p.toReal) (weight.prod volume) ∧
      (∫ z, ∫ x, ‖F z x‖ ^ p.toReal ∂volume ∂weight) ≤ B ^ p.toReal := by
  have h₀ := (zero_lt_one.trans_le hp).ne'
  have he : ∀ᵐ z ∂weight, (∫ x, ‖F z x‖ ^ p.toReal) ≤ B ^ p.toReal := by
    filter_upwards [hb] with z hz
    rw [← lp_power hp ht hz.1]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hz.2 ENNReal.toReal_nonneg
  have hm' : AEStronglyMeasurable (fun z : Vel × Vel => ‖F z.1 z.2‖ ^ p.toReal)
      (weight.prod volume) :=
    (Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hm.norm
  have hi : Integrable (fun z => ∫ x, ‖F z x‖ ^ p.toReal) weight := by
    apply Integrable.of_bound hm'.integral_prod_right' (B ^ p.toReal)
    filter_upwards [he] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact hz
  constructor
  · refine (integrable_prod_iff hm').mpr
      ⟨hb.mono fun _ h => h.1.integrable_norm_rpow h₀ ht, ?_⟩
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hi
  · exact (integral_mono_ae hi (integrable_const _) he).trans_eq (by simp)

/-- A uniform spatial Lᵖ estimate passes to a probability average.
The integrand is integrable in the averaging variable for almost every
spatial position. -/
theorem average_bound {F : Vel → Vel → Vel} {B : ℝ}
    (hp : 1 ≤ p) (ht : p ≠ ⊤) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable (Function.uncurry F) (weight.prod volume))
    (hb : ∀ᵐ z ∂weight, MemLp (F z) p volume ∧ lp p (F z) ≤ B) :
    (∀ᵐ x ∂volume, Integrable (fun z => F z x) weight) ∧
    MemLp (fun x => ∫ z, F z x ∂weight) p volume ∧
    lp p (fun x => ∫ z, F z x ∂weight) ≤ B := by
  have h₀ := (zero_lt_one.trans_le hp).ne'
  obtain ⟨hi, hc⟩ := family_power hp ht hm hb
  have hv : ∀ᵐ x ∂volume, MemLp (fun z => F z x) p weight := by
    filter_upwards [hi.prod_left_ae, hm.prodMk_right] with x hx hx'
    exact (integrable_norm_rpow_iff hx' h₀ ht).mp hx
  have he : ∀ᵐ x ∂volume, ‖∫ z, F z x ∂weight‖ ^ p.toReal ≤
      ∫ z, ‖F z x‖ ^ p.toReal ∂weight :=
    hv.mono fun _ hx => jensen hp ht hx
  let g := fun x => ∫ z, F z x ∂weight
  have hmg : AEStronglyMeasurable g volume := hm.prod_swap.integral_prod_right'
  have hg : MemLp g p volume := by
    apply (integrable_norm_rpow_iff hmg h₀ ht).mp
    refine hi.integral_prod_right.mono'
      ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hmg.norm) ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx
  refine ⟨hv.mono fun _ hx => hx.integrable hp, hg, ?_⟩
  apply (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg hB (ENNReal.toReal_pos h₀ ht)).mp
  change lp p g ^ p.toReal ≤ _
  rw [lp_power hp ht hg]
  refine (integral_mono_ae (hg.integrable_norm_rpow h₀ ht) hi.integral_prod_right he).trans ?_
  rw [integral_integral_swap (f := fun z x => ‖F z x‖ ^ p.toReal) hi] at hc
  exact hc

end BoltzmannBlowup.Fluid.Rough
