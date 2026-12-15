module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Average
public import BoltzmannBlowup.Fluid.Space.Sobolev
public import BoltzmannBlowup.Fluid.Space.Tails

/-!
# The half-power of the longitudinal scale

For `eq:free`, interpolate the L¹ and L∞ estimates for the derivative
to obtain an L² cost of order √K. The velocity average itself is in L⁶
by the same argument. Sobolev's inequality now gives the X estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Vel → Vel → E} {K A s : ℝ}

/-- The average lies in the function space required by the homogeneous
Sobolev inequality. The precise L⁶ constant is unnecessary. -/
theorem average_six (hf : Sample f) (hK : 0 < K) (ha : 0 ≤ A)
    (hb : ∀ y w, ‖f y w‖ ≤ A * weight K (K • w) (y + s • (K • w))) :
    MemLp (average f) 6 volume := by
  obtain ⟨hi,_,hu⟩ := average_bounds hf hK ha hb
  rw [← integrable_norm_rpow_iff hi.aestronglyMeasurable (by norm_num) (by norm_num)]
  norm_num
  refine (hi.norm.const_mul ((windowMass * A)^5)).mono'
    (hf.average_smooth.continuous.norm.pow 6).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity),pow_succ _ 5]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu y) _) (norm_nonneg _)

/-- Interpolation costs the square root of the full longitudinal length.
This estimate also applies to a continuous-linear-map valued sample. -/
theorem average_two (hf : Sample f) (hK : 0 < K) (ha : 0 ≤ A)
    (hb : ∀ y w, ‖f y w‖ ≤ A * weight K (K • w) (y + s • (K • w))) :
    MemLp (average f) 2 volume ∧
      (eLpNorm (average f) 2 volume).toReal ≤
        windowMass * A * Real.sqrt weightMass * Real.sqrt K := by
  obtain ⟨hi,h₁,hu⟩ := average_bounds hf hK ha hb
  have hs (y : Vel) : ‖average f y‖^2 ≤ windowMass * A * ‖average f y‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu y) (norm_nonneg _)
  have m := hi.norm.const_mul (windowMass * A)
  have hj : Integrable (fun y => ‖average f y‖^2) :=
    m.mono' (hf.average_smooth.continuous.norm.pow 2).aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs y)
  have h := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hj
  refine ⟨h,?_⟩
  have hx := integral_mono hj m hs
  rw [integral_const_mul] at hx
  have ha' := mul_nonneg windowMass_nonneg ha
  have he := hx.trans (mul_le_mul_of_nonneg_left h₁ ha')
  rw [real_eLpNorm_eq h (by norm_num) (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha',
    Real.sqrt_mul weightMass_nonneg,mul_assoc (windowMass*A)]

/-- X estimate for the first moment of a smooth, velocity-supported
sample. All constants are independent of the translation parameter s. -/
theorem average_xNorm : ∃ C > (0:ℝ), ∀ (f : Vel → Vel → Vel) (K A s : ℝ),
    Sample f → 0 < K → 0 ≤ A →
    (∀ y w, ‖f y w‖ ≤ A * weight K (K • w) (y + s • (K • w))) →
    (∀ y w, ‖dy f y w‖ ≤ A * weight K (K • w) (y + s • (K • w))) →
    MemX (average f) ∧ xNorm (average f) ≤ C * A * Real.sqrt K := by
  obtain ⟨C,hC,hSob⟩ := sobolev_X
  have hw := windowMass_nonneg
  refine ⟨C * 3 * windowMass * Real.sqrt weightMass + 1,by positivity,?_⟩
  intro f K A s hf hK ha hb hd
  have h₆ := average_six hf hK ha hb
  obtain ⟨h₂,h₂'⟩ := average_two hf.derivative hK ha hd
  have hm (i : Fin 3) : AEStronglyMeasurable (spatialDerivative i (average f)) volume :=
    ((hf.average_smooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  have he (i : Fin 3) (y : Vel) :
      ‖spatialDerivative i (average f) y‖ ≤ ‖average (dy f) y‖ := by
    rw [spatialDerivative,hf.average_derivative]
    exact ((average (dy f) y).le_opNorm (axis i)).trans_eq (by rw [axis_norm,mul_one])
  have hx : MemX (average f) :=
    ⟨hf.average_smooth,h₆,fun i => h₂.mono (hm i) (.of_forall (he i))⟩
  refine ⟨hx,(hSob _ hx).trans ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (real_eLpNorm_mono (hm i) h₂ (he i)).trans h₂'
  refine (mul_le_mul_of_nonneg_left hs hC.le).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [mul_nonneg ha (Real.sqrt_nonneg K)]

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
