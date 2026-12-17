module

public import Landau.Numeric.EntropyBounds
public import Landau.Numeric.Moments
public import Landau.Data.EntropyTrace

/-!
# Explicit bounds for absolute entropy, entropy flux and position

Section 4.1 of Theorem 1 (`theo:main`). These estimates use only the
two-sided comparison with the free profile. They hold at all times in
the closed interval, including for the time-one trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace Landau.Numeric

/-- Absolute convergence and quantitative estimates for a phase slice,
including the extra velocity bracket needed for the entropy flux. -/
structure EntropyMoments (ε : ℝ) (F : Phase → ℝ) : Prop where
  /-- Pointwise nonnegativity of the density. -/
  nonneg : ∀ z, 0 ≤ F z
  /-- Finite absolute entropy. -/
  entropy_integrable : Integrable (fun z => F z * |log (F z)|) (volume.prod volume)
  /-- Finite second spatial moment. -/
  position_integrable : Integrable (fun z => ‖z.1‖ ^ 2 * F z) (volume.prod volume)
  /-- Absolute integrability with one extra velocity weight. -/
  flux_integrable :
    Integrable (fun z => bracket z.2 * (F z * |log (F z)|)) (volume.prod volume)
  /-- Numerical bound for the absolute entropy. -/
  entropy_le : (∫ z, F z * |log (F z)| ∂volume.prod volume) ≤ 3072 * ε * (27 + |log ε|)
  /-- Numerical bound for the spatial second moment. -/
  position_le : (∫ z, ‖z.1‖ ^ 2 * F z ∂volume.prod volume) ≤ 9216 * ε
  /-- Numerical bound for the velocity-weighted absolute entropy. -/
  flux_le : (∫ z, bracket z.2 * (F z * |log (F z)|) ∂volume.prod volume) ≤
    3072 * ε * (27 + |log ε|)

variable {ε s : ℝ} {F : Phase → ℝ}

/-- A bound on the modulus of the signed entropy follows as well. -/
theorem EntropyMoments.abs_entropy_le (h : EntropyMoments ε F) :
    |entropy F| ≤ 3072 * ε * (27 + |log ε|) := by
  rw [entropy, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h.entropy_integrable
    (.of_forall fun z => ?_)).trans h.entropy_le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg z)]

private theorem integral_moving_le {A : ℝ} (hA : 0 ≤ A) (hm : Measurable F)
    (h : ∀ z, 0 ≤ F z ∧ F z ≤ A * energyEnvelope (z.1 + s • z.2,z.2)) :
    Integrable F (volume.prod volume) ∧ (∫ z, F z ∂volume.prod volume) ≤ A * 768 := by
  obtain ⟨hi, hb⟩ := integral_le_of_sheared_majorant (s := s) hm
    (integrable_energyEnvelope.const_mul A) h
  rw [integral_const_mul] at hb
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left integral_energyEnvelope_le hA)⟩

/-- The same estimates apply before focusing and at the trace. The
constants are independent of the remaining time s. -/
theorem entropy_moments (hε : 0 < ε) (hs : s ∈ Icc (0:ℝ) 1) (hm : Measurable F)
    (h : ∀ z, ε * P (z.1 + s • z.2) z.2 / 2 ≤ F z ∧
      F z ≤ 2 * ε * P (z.1 + s • z.2) z.2) : EntropyMoments ε F := by
  let E := fun z => F z * |log (F z)|
  let X := fun z => ‖z.1‖ ^ 2 * F z
  let R := fun z => bracket z.2 * E z
  have hE : Measurable E := hm.mul (continuous_abs.measurable.comp (measurable_log.comp hm))
  have hX : Measurable X := (measurable_fst.norm.pow_const 2).mul hm
  have hR : Measurable R := (continuous_bracket.measurable.comp measurable_snd).mul hE
  have hf (z : Phase) : 0 ≤ F z := (half_pos (mul_pos hε (P_pos _ _))).le.trans (h z).1
  have he (z : Phase) : 0 ≤ E z := mul_nonneg (hf z) (abs_nonneg _)
  have hr (z : Phase) : R z ≤
      4 * ε * (27 + |log ε|) * energyEnvelope (z.1 + s • z.2,z.2) :=
    entropy_flux_le hε (h z).1 (h z).2
  have ha : 0 ≤ 4 * ε * (27 + |log ε|) := by positivity
  have iE := integral_moving_le (s := s) ha hE fun z =>
    ⟨he z, (le_mul_of_one_le_left (he z) (one_le_bracket _)).trans (hr z)⟩
  have iX := integral_moving_le (s := s) (by positivity : 0 ≤ 12 * ε) hX fun z =>
    ⟨mul_nonneg (sq_nonneg _) (hf z), position_le hε hs (h z).2⟩
  have iR := integral_moving_le (s := s) ha hR fun z =>
    ⟨mul_nonneg (bracket_pos _).le (he z), hr z⟩
  exact ⟨hf, iE.1, iX.1, iR.1, iE.2.trans_eq (by ring), iX.2.trans_eq (by ring),
    iR.2.trans_eq (by ring)⟩

/-- In particular the quantitative bounds hold for the initial datum. -/
theorem initial_entropy_moments (hε : 0 < ε) :
    EntropyMoments ε (fun z => datum ε z.1 z.2) := by
  refine entropy_moments hε (s := 1) ⟨zero_le_one, le_rfl⟩
    ((datum_analytic ε).contDiff (n := 2)).continuous.measurable (fun z => ?_)
  have hp := mul_pos hε (P_pos (z.1 + z.2) z.2)
  simp only [one_smul, datum]
  constructor <;> linarith only [hp]

end Landau.Numeric
