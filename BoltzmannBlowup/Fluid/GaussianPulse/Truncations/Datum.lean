module

public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Segment
public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Rapid

/-!
# Preparation for closed-slab regularity at a fixed cutoff

Section 5.2 (`eq:datum`). Choose an auxiliary reference time later
than the whole interval on which a given exact solution is defined.
The compensated Gaussian datum satisfies the ordinary and moving
estimates even with this change of reference time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Truncations

open Pulse
open BoltzmannBlowup.Fluid.Regular (parameters)

variable {ε T U B c δ d a : ℝ} {S : Packets} {N : ℕ} {u : Field}
  {G : ℝ → Gas} {F : Gas} {b : Bool}

/-- A fixed compensated finite sum satisfies the smooth initial data
conditions for every reference time. -/
theorem segment_data (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) (hv : Data.Valid S N)
    (hu : 0 ≤ U) (hg : Regular.Background ε T U δ u G) (ha : a ∈ parameters ε) (j : ℕ)
    (hi : Mild.Initial ε T (G a) (segment ε T S d N j) F) (τ : ℝ) :
    Classical.Data ε τ F (fun _ => F) := by
  have hA := (TruncatedJets.regular_slab hg.toRegularFamily ha).rapid
    (show (0:ℝ) ∈ Icc 0 U from ⟨le_rfl,hu⟩)
  have hJ := InitialEstimates.segment_rapid hε hd hv j
    (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
  have hc := Real.exp_pos (T / ε^2)
  have hr : Classical.Rapid (Function.uncurry (F 0)) := by
    have hi' : Function.uncurry (F 0) = fun z : Phase =>
        G a 0 z.1 z.2 + Real.exp (T / ε^2) * segment ε T S d N j 0 z.1 z.2 :=
      funext fun z => hi z.1 z.2
    rw [hi']
    exact hA.combine hJ hc.le
  refine Classical.Data.of_joint (fun _ => hr) (fun η hη => .of_forall fun _ x v => ?_)
    (fun m => ?_) (fun m => ?_)
  · rw [sub_self,abs_zero]
    exact mul_nonneg hη.le (Gain.envelope_pos ..).le
  · obtain ⟨K,hK,hk⟩ := hr.ordinary ε τ m
    exact ⟨K,hK,fun _ => hk⟩
  · obtain ⟨R,hR,hs⟩ := hg.support
    obtain ⟨A,hA',ha'⟩ := hA.joint hR (hs a ha) ε τ m
    obtain ⟨J,hJ',hj⟩ := segment_transform hε hT hd hv j τ m
    refine ⟨A + Real.exp (T / ε^2) * J,by positivity,fun _ x v => ?_⟩
    have he : transform ε τ F x v = fun p =>
        transform ε τ (G a) x v p + Real.exp (T / ε^2) *
          transform ε τ (segment ε T S d N j) x v p := funext fun _ => hi _ _
    rw [he]
    refine (Classical.sum_derivative (Classical.transform_smooth hA.smooth ε τ x v)
      (Classical.transform_smooth hJ.smooth ε τ x v) hc.le 0 m).trans ?_
    exact (add_le_add (ha' x v) (mul_le_mul_of_nonneg_left (hj x v) hc.le)).trans_eq (by ring)

/-- Arbitrary polynomial velocity bounds on the whole interval from
rapid decay of the exact initial gas. -/
theorem velocity_power (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T+1) (hB : 0 < B)
    (hf : Mild.Solution ε T U B F) (hr : Classical.Rapid (Function.uncurry (F 0))) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤
      C * bracket v ^ (-(m : ℝ)) := by
  obtain ⟨A,hA,ha⟩ := hr.bound 0 (m+2)
  obtain ⟨C,hC,h⟩ := Mild.polynomial_propagation hε hT.le hU hB.le
    (show (1:ℝ) < ((m+2 : ℕ) : ℝ) by norm_cast; omega)
  have hi (x v : Vel) : |F 0 x v| ≤ (A+1) * bracket v ^ (-(↑(m+2 : ℕ) : ℝ)) := by
    have he := ha (x,v)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at he
    rw [← TruncatedJets.tail_eq,TruncatedJets.tail,le_mul_inv_iff₀ (pow_pos (bracket_pos v) _),
      mul_comm]
    exact he.trans (lt_add_one A).le
  refine ⟨C * (A+1),by positivity,fun t ht x v => (h (by positivity) hf hi t ht x v).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Gain.decay_mono (by norm_cast; omega) v) (by positivity)

end BoltzmannBlowup.Fluid.GaussianPulse.Truncations
