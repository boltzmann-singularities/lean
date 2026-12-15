module

public import BoltzmannBlowup.Fluid.Pulse.Geometry
public import BoltzmannBlowup.Fluid.Space.Algebra
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Spatial decay and the X norm

A free packet error will have its value and first derivative bounded
by a multiple of a fixed weight. We choose the exponent strictly between
3/2 and 2, so that both terms of the norm in `eq:free` are finite.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

open scoped ENNReal

/-- An inverse power of the bracket is integrable above the dimension. -/
theorem integrable_power {a : ℝ} (ha : 3 < a) :
    Integrable (fun y : Vel => bracket y ^ (-a)) := by
  have hd : (Module.finrank ℝ Vel : ℝ) < a := by simpa [Vel] using ha
  convert! (integrable_rpow_neg_one_add_norm_sq (μ := volume) hd) using 1
  funext y
  exact (Real.rpow_div_two_eq_sqrt _ (by positivity : 0 ≤ 1 + ‖y‖^2)).symm

/-- Membership of an inverse power in a finite Lebesgue space. -/
theorem memLp_power {a : ℝ} {p : ℝ≥0∞} (ha : 3 < a * p.toReal) :
    MemLp (fun y : Vel => bracket y ^ (-a)) p volume := by
  have hp : p ≠ 0 := fun h => by norm_num [h] at ha
  have hp' : p ≠ ⊤ := fun h => by norm_num [h] at ha
  have hc : Continuous (fun y : Vel => bracket y ^ (-a)) :=
    (show Continuous bracket by unfold bracket; fun_prop).rpow_const
      (fun y => Or.inl (bracket_pos y).ne')
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable hp hp']
  convert! integrable_power ha using 1
  funext y
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos y).le _),
    ← Real.rpow_mul (bracket_pos y).le, neg_mul]

/-- Comparison with a real majorant, including the value of the norm. -/
theorem lp_comparison {E : Type*} [NormedAddCommGroup E] {f : Vel → E} {g : Vel → ℝ}
    {p : ℝ≥0∞} {μ : Measure Vel} {C : ℝ} (hC : 0 ≤ C)
    (hf : Continuous f) (hg : MemLp g p μ) (h : ∀ y, ‖f y‖ ≤ C * g y) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ C * (eLpNorm g p μ).toReal := by
  have hb : ∀ y, ‖f y‖ ≤ (C • g) y := h
  have hm := hg.const_smul C
  refine ⟨hm.mono' hf.aestronglyMeasurable (ae_of_all _ hb),
    (ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_real hf.aestronglyMeasurable hb)).trans_eq ?_⟩
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg hC]

/-- Spatial decay common to both current errors and their gradients. -/
def spatialDecay (y : Vel) := bracket y ^ (-(151:ℝ)/100)

/-- Constants from integrating the spatial weight in dimension three. -/
def spatialCost := (eLpNorm spatialDecay 6 volume).toReal +
    3 * (eLpNorm spatialDecay 2 volume).toReal

/-- Nonnegativity of the spatial norm constant. -/
theorem spatialCost_nonneg : 0 ≤ spatialCost := by unfold spatialCost; positivity

/-- A convenient X estimate using a single majorant for the whole first jet. -/
theorem xNorm_decay {f : Vel → Vel} {A : ℝ} (hA : 0 ≤ A) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y, ‖f y‖ ≤ A * spatialDecay y ∧ ‖fderiv ℝ f y‖ ≤ A * spatialDecay y) :
    MemX f ∧ xNorm f ≤ A * spatialCost := by
  have h6 : MemLp spatialDecay 6 volume := by
    unfold spatialDecay
    rw [neg_div]
    exact memLp_power (by norm_num)
  have h2 : MemLp spatialDecay 2 volume := by
    unfold spatialDecay
    rw [neg_div]
    exact memLp_power (by norm_num)
  obtain ⟨h₁,h₂⟩ := lp_comparison hA hf.continuous h6 (fun x => (h x).1)
  have hg (i : Fin 3) : MemLp (spatialDerivative i f) 2 volume ∧
      (eLpNorm (spatialDerivative i f) 2 volume).toReal ≤
        A * (eLpNorm spatialDecay 2 volume).toReal := by
    refine lp_comparison hA ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) h2 ?_
    intro y
    apply ((fderiv ℝ f y).le_opNorm (axis i)).trans
    rw [axis_norm, mul_one]
    exact (h y).2
  refine ⟨⟨hf,h₁,fun i => (hg i).1⟩, ?_⟩
  rw [xNorm, spatialCost, mul_add]
  refine add_le_add h₂ ((Finset.sum_le_sum (s := Finset.univ) fun i _ => (hg i).2).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end BoltzmannBlowup.Fluid.Pulse
