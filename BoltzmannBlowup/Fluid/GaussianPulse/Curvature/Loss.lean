module

public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Transfer
public import BoltzmannBlowup.Fluid.Conclusion.Loss

/-!
# Endpoint curvature from the physical density gap

At zero velocity the gain and the spatial variation of the frozen
factor in the loss cost $O(h)$. The positive lower bound at the
centre gives an explicit coefficient in the transport of `eq:diff`
to the second derivative estimate of Remark 3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open Mild Perturb

variable {ε T U B A c δ L k l : ℝ} {u : Field} {G H F : Gas}

/-- A lower bound at the phase origin on the second half of the
time interval suffices to bound the time derivative of the second sample. -/
theorem GapAt.loss_floor (h : GapAt T F k) (hk : 0 < k) (hT : 0 < T) (hU : T ≤ U)
    (hl : 0 < l) (hlo : ∀ t ∈ Ico (T/2) T, l ≤ F t 0 0)
    (he : Perturbation ε T U B c δ true G H F)
    (hr : ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ L)
    (hb : SpatialBound ε T U B A F) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      T-t ∈ Icc (radius n ^ ((371:ℝ)/192) / 2) (radius n ^ ((371:ℝ)/192)) →
      ∃ z : ℝ, (ε^2)⁻¹ * (l/2) * k * radius n ^ ((1:ℝ)/128) ≤ z ∧
        HasDerivAt (secondSample F (radius n)) z t := by
  obtain ⟨R,_,hf⟩ := gainZero_increment hb
  have h₁ := increment_small (2*R*(1+L)) (mul_pos (half_pos hl) hk)
  filter_upwards [h,window_zero.eventually_lt_const (half_pos hT),h₁] with n hn hs hstep t ht
  have hp := radius_pos n
  have hτ := Real.rpow_pos_of_pos hp ((371:ℝ)/192)
  have ht₀ : t ∈ Ico (T/2) T := ⟨by linarith only [hs,ht.2],by linarith only [hτ,ht.1]⟩
  have ht' : t ∈ Ioo 0 T := ⟨(half_pos hT).trans_le ht₀.1,ht₀.2⟩
  have hu : t ∈ Icc 0 U := ⟨ht'.1.le,ht'.2.le.trans hU⟩
  rw [mul_assoc _ k]
  refine loss_sample (L := L) he.toSolution hU ht' hp
    (mul_pos hk (Real.rpow_pos_of_pos hp _)) hl
    (hlo t ht₀) (hf t hu) ?_ (hn t ht) ?_
  · intro x
    rw [abs_of_nonneg (show 0 ≤ rho F t x from integral_nonneg
      fun v => (he.positive t hu x v).le)]
    exact hr t ⟨ht'.1.le,ht'.2⟩ x
  · rwa [← mul_assoc (l / 2)]

/-- The equation at zero velocity turns a total density gap into a
positive time derivative of the oppositely signed second sample. -/
theorem GapAt.loss (h : GapAt T F k) (hk : 0 < k) (hT : 0 < T) (hU : T ≤ U) (hc : 0 < c)
    (he : Perturbation ε T U B c δ true G H F)
    (hr : ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ L)
    (hb : SpatialBound ε T U B A F) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      T-t ∈ Icc (radius n ^ ((371:ℝ)/192) / 2) (radius n ^ ((371:ℝ)/192)) →
      ∃ z : ℝ, (ε^2)⁻¹ * (c*M 0/2) * k * radius n ^ ((1:ℝ)/128) ≤ z ∧
        HasDerivAt (secondSample F (radius n)) z t := by
  refine h.loss_floor hk hT hU (mul_pos hc (M_pos 0)) ?_ he hr hb
  intro t ht
  have hu : t ∈ Icc 0 U := ⟨(half_pos hT).le.trans ht.1,ht.2.le.trans hU⟩
  simpa only [thermalTail_zero] using he.lower t hu 0 0

/-- A uniform lower bound at the phase origin up to the focus gives
the explicit dependence of the curvature rate on that lower bound. -/
theorem GapAt.breakdown_floor (h : GapAt T F k) (hk : 0 < k)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hl : 0 < l) (hlo : ∀ t ∈ Ico (T/2) T, l ≤ F t 0 0)
    (he : Perturbation ε T U B c δ true G H F)
    (hr : ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ L)
    (hb : SpatialBound ε T U B A F)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))) :
    AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧
      SecondDerivativeRateAt T F (k*l/(8*ε^2)) := by
  have ha (t) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (axisSlice F t) :=
    (hs t ⟨ht.1.le,ht.2⟩).comp (f := fun r : ℝ => (r • axis 0,(0:Vel))) (by fun_prop)
  have hw := h.loss_floor hk hT hU hl hlo he hr hb
  have hrate := rate_of_windows_at hT ha hw
  rw [show (ε^2)⁻¹ * (l/2) * k / 4 = k*l/(8*ε^2) by ring] at hrate
  have h₂ := hrate.unbounded (by positivity)
  refine ⟨h₂,h₂.third ha (B := B * 2) ?_,hrate⟩
  intro t ht y
  exact (he.bound t ⟨ht.1.le,ht.2.le.trans hU⟩ (y • axis 0) 0).trans
    (mul_le_mul_of_nonneg_left (Gain.envelope_le_two _ _ _ _ _) hb.pos.le)

/-- The quantitative lower bound for a gap measured on the total
density, using its positive lower bound in the loss term. -/
theorem GapAt.breakdown (h : GapAt T F k) (hk : 0 < k)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hc : 0 < c)
    (he : Perturbation ε T U B c δ true G H F)
    (hr : ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ L)
    (hb : SpatialBound ε T U B A F)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))) :
    AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧
      SecondDerivativeRateAt T F (k*c*M 0/(8*ε^2)) := by
  rw [mul_assoc k]
  refine h.breakdown_floor hk hε hT hU (mul_pos hc (M_pos 0)) ?_ he hr hb hs
  intro t ht
  have hu : t ∈ Icc 0 U := ⟨(half_pos hT).le.trans ht.1,ht.2.le.trans hU⟩
  simpa only [thermalTail_zero] using he.lower t hu 0 0

/-- The bound in Remark 3 at the precise dyadic endpoints, including
the dependence on the lower Maxwellian coefficient and kinetic scale.
The coefficient $k$ is measured on the free density. -/
theorem spatial_breakdown (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hc : 0 < c)
    (he : Perturbation ε T U B c δ true G H F)
    (hr : ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ L)
    (hb : SpatialBound ε T U B A F)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hj : Current.Output ε T u H F)
    (hh : ∀ t < T, ContDiff ℝ ∞ (rho H t))
    (hd : GapAt T H k) (hk : 0 < k) :
    AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧
      SecondDerivativeRateAt T F (k*c*M 0/(16*ε^2)) := by
  obtain ⟨h₂,h₃,hrate⟩ := (hd.transfer hk hT hh hj).breakdown (half_pos hk) hε hT hU hc
    he hr hb hs
  rw [show k/2*c*M 0/(8*ε^2) = k*c*M 0/(16*ε^2) by ring] at hrate
  exact ⟨h₂,h₃,hrate⟩

end BoltzmannBlowup.Fluid.GaussianPulse
