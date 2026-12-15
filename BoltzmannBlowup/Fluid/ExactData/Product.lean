module

public import BoltzmannBlowup.Fluid.ExactData.Frame
public import BoltzmannBlowup.Fluid.Lift.Schwartz

/-!
# Separated Schwartz functions in parameters and velocity

The Gaussian representation of §2 (`sec:regular`, `eq:approx`)
uses a single Schwartz function of the expansion parameter, thermal
amplitude, position and velocity. We first separate the last variable
from the three base variables before changing the velocity argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open scoped SchwartzMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem pullback (f : 𝓢(F,ℝ)) (L : E →L[ℝ] F) (m n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z,
      (1+‖L z‖)^m * ‖iteratedFDeriv ℝ n (f ∘ L) z‖ ≤ A := by
  obtain ⟨C,hC,hc⟩ := Lift.rapid f m n
  refine ⟨C*‖L‖^n,by positivity,fun z => ?_⟩
  have hh := Lift.norm_affine f L 0 z n
  simp only [zero_add] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+‖L z‖)^m)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc _) (by positivity)

/-- Product of two Schwartz functions on different normed spaces. -/
def separated (f : 𝓢(E,ℝ)) (g : 𝓢(F,ℝ)) : 𝓢(E × F,ℝ) where
  toFun z := f z.1 * g z.2
  smooth' := by fun_prop
  decay' m n := by
    let L := ContinuousLinearMap.fst ℝ E F
    let R := ContinuousLinearMap.snd ℝ E F
    choose A hA ha using fun i => pullback f L m i
    choose B hB hb using fun i => pullback g R m i
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A i * B (n-i)),fun z => ?_⟩
    have hh := norm_iteratedFDeriv_mul_le ((f.smooth ⊤).comp L.contDiff)
      ((g.smooth ⊤).comp R.contDiff) z (n := n) (by exact_mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (norm_nonneg z) m)).trans ?_
    rw [Finset.mul_sum]
    have hz : ‖z‖ ≤ (1+‖L z‖)*(1+‖R z‖) := by
      change max ‖L z‖ ‖R z‖ ≤ _
      apply max_le <;> nlinarith [norm_nonneg (L z),norm_nonneg (R z)]
    have hd := pow_le_pow_left₀ (norm_nonneg z) hz m
    rw [mul_pow] at hd
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
    have hl := mul_le_mul (ha i z) (hb (n-i) z) (by positivity) (hA i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    exact le_of_eq (by ring)

/-- Multiply a compactly supported smooth base coefficient by √M. -/
theorem product {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ F : 𝓢(Domain,ℝ), ∀ z, F z = f z.1 * sqrtM z.2 := by
  obtain ⟨G,hG⟩ := schwartz_sqrtM
  refine ⟨separated (hc.toSchwartzMap hf) G,fun z => ?_⟩
  change f z.1 * G z.2 = _
  rw [hG]


end BoltzmannBlowup.Fluid.Thermal.ExactData
