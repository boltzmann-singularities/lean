module

public import BoltzmannBlowup.Fluid.Spectral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Extracting a square-integrable density

For the compact part of the collision form in Remark 4 after
`sec:conclude`, a bound for all nonnegative tests on the mixed
velocity pair yields an L² kernel by the Radon–Nikodym theorem.
The kernel represents signed test integrals as well.
The main declaration is `density`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Spectral

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {p : X → Y} {w : X → ℝ} {K : Y → ℝ}

private theorem dominated_map (hp : Measurable p) (hw : Measurable w)
    (h : ∀ F : Y → ℝ≥0∞, Measurable F →
      (∫⁻ x, F (p x) * ENNReal.ofReal (w x) ∂μ) ≤ ∫⁻ y, F y * ENNReal.ofReal (K y) ∂ν) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).map p ≤
      ν.withDensity (fun y => ENNReal.ofReal (K y)) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  let F := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hm : Measurable F := measurable_const.indicator hs
  rw [← one_mul (((μ.withDensity (fun x => ENNReal.ofReal (w x))).map p) s),
    ← lintegral_indicator_const hs, lintegral_map hm hp,
    lintegral_withDensity_eq_lintegral_mul μ hw.ennreal_ofReal (g := fun x => F (p x)) (hm.comp hp)]
  refine Eq.trans_le ?_ ((h F hm).trans_eq ?_)
  · exact lintegral_congr fun x => mul_comm _ _
  · rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    exact lintegral_congr fun y => by simp [F, Set.indicator]

variable [SigmaFinite ν]

/-- A weighted pushforward dominated by an L² density itself has an
L² density. The integral formula applies to arbitrary measurable
real functions, with the usual zero convention for nonintegrability. -/
theorem density {K : Y → ℝ} (hp : Measurable p) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hk : MemLp K 2 ν) (hK : ∀ y, 0 ≤ K y)
    (h : ∀ F : Y → ℝ≥0∞, Measurable F →
      (∫⁻ x, F (p x) * ENNReal.ofReal (w x) ∂μ) ≤ ∫⁻ y, F y * ENNReal.ofReal (K y) ∂ν) :
    ∃ k : Y → ℝ, Measurable k ∧ MemLp k 2 ν ∧
      ∀ f : Y → ℝ, Measurable f → (∫ x, w x * f (p x) ∂μ) = ∫ y, k y * f y ∂ν := by
  let κ := (μ.withDensity (fun x => ENNReal.ofReal (w x))).map p
  let C := fun y => ENNReal.ofReal (K y)
  have hd : κ ≤ ν.withDensity C := dominated_map hp hw h
  have hκ : κ ≪ ν := hd.absolutelyContinuous.trans (withDensity_absolutelyContinuous ν C)
  have : SigmaFinite (ν.withDensity C) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  have : SigmaFinite κ := Measure.sigmaFinite_of_le _ hd
  have hb : κ.rnDeriv ν ≤ᵐ[ν] C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro s hs _
    rw [← withDensity_apply C hs]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (hd s)
  let k (y) := (κ.rnDeriv ν y).toReal
  have hm : Measurable k := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine ⟨k,hm,hk.mono' hm.aestronglyMeasurable ?_,fun f hf => ?_⟩
  · filter_upwards [hb] with y hy
    have hh := ENNReal.toReal_mono (show C y ≠ ∞ from ENNReal.ofReal_ne_top) hy
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact hh.trans_eq (ENNReal.toReal_ofReal (hK y))
  · refine Eq.trans ?_ (integral_toReal_rnDeriv_mul (f := f) hκ).symm
    unfold κ
    rw [integral_map_of_stronglyMeasurable hp hf.stronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

end BoltzmannBlowup.Fluid.Spectral
