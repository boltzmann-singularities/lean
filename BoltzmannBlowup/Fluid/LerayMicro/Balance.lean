module

public import BoltzmannBlowup.Fluid.LerayMicro.StaticProbe

/-!
# The static moment balance for the acoustic system

For Remark 4 (`sec:conclude`), the weak equation of the gas gives
an exact balance for the truncated moments and an error estimate
for replacing their endpoint values by the pressure and momentum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.MomentBalance

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy Source
open Pressure (D)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {U C : ℝ} {W ψ : Vel → ℝ}

/-- Integrating the right hand side over any subinterval before
or after regrouping the phase variables. -/
theorem rhs_integral (h : LerayEntropy.Family e F C) (hU : 0 ≤ U)
    (hw : W = Dynamic.energy ∨ ∃ j, W = coord j) (hs : Korn.Kernel ψ) (n : ℕ) :
    let g := LerayEntropy.change (e n) beta gamma (F n) ψ (test W (e n))
    let r := rhs (e n) (F n) W ψ
    Integrable r (slab U) ∧ ∀ a ∈ Icc 0 U, ∀ b ∈ Icc 0 U,
      (∫ z, r z ∂(volume.restrict (Icc a b)).prod volume) =
        (∫ t in Icc a b, ∫ p, g t p ∂volume.prod volume) / e n := by
  intro g r
  have hi : Integrable (Function.uncurry g) (window volume U) :=
    (kinetic (h.solution n U hU) hw hs).rate
  have hm : Integrable (fun z : ST => ∫ v, g z.1 (z.2,v)) (slab U) := (window_integral hi).1
  have he : (fun z : ST => (∫ v, g z.1 (z.2,v)) / e n) =ᵐ[slab U] r := by
    filter_upwards [fibre_ae h n hU] with z hz
    exact rhs_scalar hz hw ψ
  refine ⟨(hm.div_const (e n)).congr he,fun a ha b hb => ?_⟩
  have hl := Measure.restrict_mono_set (volume : Measure ℝ) (Icc_subset_Icc ha.1 hb.2)
  have hk : (volume.restrict (Icc a b)).prod volume ≤ slab U :=
    Measure.prod_mono hl le_rfl
  rw [← integral_congr_ae (ae_mono hk he),integral_div,integral_prod _ (hm.mono_measure hk)]
  refine congrArg (· / e n) (integral_congr_ae ?_)
  filter_upwards [ae_mono hl hi.prod_right_ae] with t ht
  exact (integral_prod _ ht).symm

end BoltzmannBlowup.Fluid.LerayMicro.MomentBalance

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Pressure (D)
open LerayEntropy.Dynamic LerayAveraging Averaging LerayMicro.MomentBalance

variable {e : ℕ → ℝ} {F : ℕ → Gas} {U C : ℝ} {W ψ : Vel → ℝ}

/-- Exact local conservation equation for the renormalised, truncated
moment, with a uniform approximation of the pairing at the endpoints. -/
theorem Family.balance (h : Family e F C) (hU : 0 < U)
    (hw : W = energy ∨ ∃ j, W = coord j) (hs : Korn.Kernel ψ) :
    (∀ n t, 0 ≤ t → Integrable (fun x => ψ x * Dynamic.moment (e n) (F n) W (t,x))) ∧
    (∀ n, Integrable (fun z => (∑ i, D i ψ z.2 * transport (e n) (F n) W i z) +
      ψ z.2 * Dynamic.defect (e n) (F n) W z) (slab U)) ∧
    (∀ n, ∀ a ∈ Icc 0 U, ∀ b ∈ Icc 0 U, a ≤ b →
      (∫ x, ψ x * Dynamic.moment (e n) (F n) W (b,x)) -
      (∫ x, ψ x * Dynamic.moment (e n) (F n) W (a,x)) =
        ∫ z, (∑ i, D i ψ z.2 * transport (e n) (F n) W i z) +
          ψ z.2 * Dynamic.defect (e n) (F n) W z
          ∂(volume.restrict (Icc a b)).prod volume) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n t, 0 ≤ t →
      |(∫ x, ψ x * Dynamic.moment (e n) (F n) W (t,x)) -
        ∫ x, (∫ v, 2 * sqrtM v * fluct (e n) (F n) t x v * W v) * ψ x| ≤ δ n := by
  have hr := rhs_integral h hU.le hw hs
  refine ⟨fun n t ht => (endpoint (h.solution n t ht) hw hs ⟨ht,le_rfl⟩).1,
    fun n => (hr n).1,?_,trace_error h hw hs⟩
  intro n a ha b hb hab
  have hf := h.solution n U hU.le
  rw [(endpoint hf hw hs hb).2,(endpoint hf hw hs ha).2,← sub_div,
    (kinetic hf hw hs).identity a ha b hb hab]
  exact ((hr n).2 a ha b hb).symm

end BoltzmannBlowup.Fluid.LerayEntropy
