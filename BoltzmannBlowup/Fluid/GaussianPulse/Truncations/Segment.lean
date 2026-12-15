module

public import BoltzmannBlowup.Fluid.GaussianPulse.Finite.Segment
public import BoltzmannBlowup.Fluid.TruncatedJets.Finite

/-!
# Weighted initial estimates at fixed Gaussian cutoff

For §5.2 (`eq:control`), full phase decay of a finite segment permits
every auxiliary spatial weight and every reference time in the affine
transformation of the datum. These estimates may depend on both ends
of the interval of shell indices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_le_norm)

namespace BoltzmannBlowup.Fluid.GaussianPulse.Truncations

open Pulse
open BoltzmannBlowup.Fluid.Regular (parameters)

variable {ε T U B c δ d a : ℝ} {S : Packets} {N : ℕ} {u : Field}
  {G : ℝ → Gas} {F : Gas} {b : Bool}

/-- Every capped phase weight controls a finite segment at the initial time,
with a bound independent of the cap. -/
theorem segment_weight (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) (hv : Data.Valid S N)
    (j k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, ∀ x v, |segment ε T S d N j 0 x v| ≤
      D * TruncatedJets.weight k R 0 x v := by
  obtain ⟨D,hD,h⟩ := segment_phase_decay hε hT hd hv j 0 (k+4)
  refine ⟨D,hD,fun R x v => ?_⟩
  have hx := (bracket_le_norm x).trans (add_le_add le_rfl (norm_fst_le (x,v)))
  have hw := (bracket_le_norm v).trans (add_le_add le_rfl (norm_snd_le (x,v)))
  have hs : TruncatedJets.size R x v ≤ 1 + ‖(x,v)‖ :=
    max_le ((min_le_right _ _).trans hx) hw
  have hs' := zero_lt_one.trans_le (TruncatedJets.size_one R x v)
  have hw' := bracket_pos v
  have hz := h (x,v)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_add] at hz
  rw [TruncatedJets.weight,TruncatedJets.tail,← mul_div_assoc,le_div_iff₀ (by positivity),
    le_mul_inv_iff₀ (by positivity),mul_assoc,mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ hs'.le hs k) (pow_le_pow_left₀ hw'.le hw 4)
    (by positivity) (by positivity)) (abs_nonneg _)).trans hz

private theorem displacement_le (ε τ : ℝ) (x v : Vel) :
    ‖Classical.displacement ε τ x v‖ ≤ (|τ/ε|+2) * (1 + ‖(x,v)‖)^2 := by
  have hv := (bracket_le_norm v).trans (add_le_add le_rfl (norm_snd_le (x,v)))
  have hx : ‖x‖ + |τ/ε| + 2 ≤ (|τ/ε|+2) * (1 + ‖(x,v)‖) := by
    nlinarith only [norm_fst_le (x,v),norm_nonneg (x,v),
      mul_nonneg (abs_nonneg (τ/ε)) (norm_nonneg (x,v))]
  rw [sq,← mul_assoc]
  exact (Classical.norm_displacement ε τ (le_refl ‖x‖) v).trans
    (mul_le_mul hx hv (bracket_pos v).le (by positivity))

/-- Full simultaneous transformations of a fixed segment are controlled
with any reference time, including one later than the focus. -/
theorem segment_transform (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) (hv : Data.Valid S N)
    (j : ℕ) (τ : ℝ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x v,
      ‖iteratedFDeriv ℝ m (transform ε τ (segment ε T S d N j) x v) 0‖ ≤
        D * Classical.weight ε τ 0 x v := by
  obtain ⟨D,hD,h⟩ := segment_phase_decay hε hT hd hv j m (2*m+6)
  let K := |τ/ε|+2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨D*K^m,by positivity,fun x v => ?_⟩
  have hw := bracket_pos v
  have hw' := (bracket_le_norm v).trans (add_le_add le_rfl (norm_snd_le (x,v)))
  rw [Classical.transform_affine]
  refine (Pulse.jet_affine (hv.segment_smooth ε T d j 0)
    (Classical.displacement ε τ x v) (x,v) m).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (displacement_le ε τ x v) m) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Classical.inverse_le_weight ε τ 0 x v) (by positivity : 0 ≤ D*K^m))
  rw [le_mul_inv_iff₀ (by positivity),mul_pow,← pow_mul]
  have hz := h (x,v)
  rw [pow_add] at hz
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' 6)
    (by positivity)).trans (by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hz (pow_nonneg hk.le m))
      unfold K
      ring)

end BoltzmannBlowup.Fluid.GaussianPulse.Truncations
