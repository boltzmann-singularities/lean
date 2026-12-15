module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Main
public import BoltzmannBlowup.Fluid.Conclusion.Curvature

/-!
# Density gaps and curvature with explicit positive coefficients

The Gaussian series in `eq:pulse` gives the power $h^{1/128}$ on
the windows of `eq:diff`. We retain the coefficient at this power and
in the corresponding curvature estimate in Remark 3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {T k a b : ℝ} {F H : Gas}

/-- A lower bound with the printed power on every sufficiently small
dyadic window in (6.3). -/
def GapAt (T : ℝ) (H : Gas) (k : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ t : ℝ,
    T-t ∈ Icc (radius n ^ ((371:ℝ)/192) / 2) (radius n ^ ((371:ℝ)/192)) →
      k * radius n ^ ((1:ℝ)/128) ≤ Pulse.diff (radius n) (rho H t)

/-- The conclusion of Remark 3, with the coefficient explicit and a
choice of the two possible endpoint times at every late dyadic step. -/
def SecondDerivativeRateAt (T : ℝ) (F : Gas) (a : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    ∃ t ∈ Ioo 0 T, (T-t = radius n ^ ((371:ℝ)/192) ∨ T-t = radius n ^ ((371:ℝ)/192)/2) ∧
      ∃ x : ℝ, |x| ≤ radius n ∧ a * radius n ^ (-(23:ℝ)/384) ≤
        |iteratedDeriv 2 (fun y => F t (y • axis 0) 0) x|

/-- The printed curvature lower bound with some positive coefficient. -/
def CurvatureRate (T : ℝ) (F : Gas) : Prop :=
  ∃ a > (0:ℝ), SecondDerivativeRateAt T F a

/-- The geometric radius written as an inverse dyadic power. -/
theorem radius_dyadic (n : ℕ) : radius n = ((2:ℝ)^n)⁻¹ := by
  rw [radius,← sc_inv,sc_one]

/-- At unit coefficient the rate is exactly the earlier statement. -/
theorem rate_one_iff : SecondDerivativeRateAt T F 1 ↔ SecondDerivativeRate T F := by
  simp only [SecondDerivativeRateAt,SecondDerivativeRate,radius_dyadic,one_mul]

/-- A strict improvement in the density exponent implies the desired
estimate with every fixed coefficient. -/
theorem gapAt_of_strict (h : Pulse.DensityGap T H) (k : ℝ) : GapAt T H k := by
  obtain ⟨r,τ,D,hpos,_,_,_,_,hscale,hmargin,he⟩ := h
  have h₁ := hmargin.const_mul k
  rw [mul_zero] at h₁
  filter_upwards [hscale,he,h₁.eventually_lt_const zero_lt_one] with n hs hn hu
  rw [← radius_dyadic] at hs
  rw [← hs.1,← hs.2]
  intro t ht
  change k * (r n ^ ((1:ℝ)/128) / D n) < 1 at hu
  rw [← mul_div_assoc,div_lt_one (hpos n).2.2] at hu
  exact hu.le.trans (hn t ht)

/-- The Gaussian pulse gives (6.3) with a coefficient chosen before
the first retained index. -/
theorem gapAt_series {S : Packets} {ε : ℝ} (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ k > (0:ℝ), ∀ᶠ N in atTop, GapAt T (series ε T S (exponent true) N) k :=
  gap hS hε T

/-- Reducing the required positive coefficient preserves the rate. -/
theorem SecondDerivativeRateAt.mono (h : SecondDerivativeRateAt T F a) (hb : b ≤ a) :
    SecondDerivativeRateAt T F b := by
  filter_upwards [h] with n hn
  obtain ⟨t,ht,hw,x,hx,hu⟩ := hn
  exact ⟨t,ht,hw,x,hx,(mul_le_mul_of_nonneg_right hb
    (Real.rpow_pos_of_pos (radius_pos n) _).le).trans hu⟩

/-- Shrinking length scales needed to localise the derivative blow-up. -/
theorem radius_zero : Tendsto radius atTop (𝓝 0) := tendsto_sc_zero (by norm_num)

/-- The time windows in (6.3) approach the focus. -/
theorem window_zero :
    Tendsto (fun n => radius n ^ ((371:ℝ)/192)) atTop (𝓝 0) := by
  simpa using radius_zero.rpow_const (p := (371:ℝ)/192) (Or.inr (by norm_num))

/-- Every positive coefficient at the curvature exponent already
forces unbounded second derivatives in arbitrarily small neighbourhoods. -/
theorem SecondDerivativeRateAt.unbounded (h : SecondDerivativeRateAt T F a) (ha : 0 < a) :
    AxisUnbounded 2 T F := by
  have hg : Tendsto (fun n => a * radius n ^ (-(23:ℝ)/384)) atTop atTop := by
    simp only [radius,sc_rpow]
    exact (tendsto_sc (by norm_num)).const_mul_atTop ha
  intro η hη M
  obtain ⟨n,hn,hs,ht,hr⟩ := (h.and ((radius_zero.eventually_lt_const hη).and
    ((window_zero.eventually_lt_const hη).and (hg.eventually (eventually_gt_atTop M))))).exists
  obtain ⟨t,ht',hw,x,hx,hu⟩ := hn
  have hf : T-t < η := by
    rcases hw with hw|hw <;> linarith
  exact ⟨t,⟨by linarith only [hf],ht'.2⟩,ht'.1,x,hx.trans_lt hs,hr.trans_le hu⟩

end BoltzmannBlowup.Fluid.GaussianPulse
