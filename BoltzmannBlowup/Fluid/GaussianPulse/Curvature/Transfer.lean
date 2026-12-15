module

public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Basic
public import BoltzmannBlowup.Fluid.Conclusion.Gap

/-!
# Preservation of dyadic density differences by the perturbation

The error gradient from `eq:rho` produces an error proportional to
$h\tau^{-1/16}$. Throughout a window from `eq:diff` this consumes
at most half of the free term for all sufficiently small dyadic radii.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε T k : ℝ} {u : Field} {H F : Gas}

/-- The attenuation error is of strictly lower order even at the
printed density exponent. -/
theorem attenuation_small (C : ℝ) (hk : 0 < k) :
    ∀ᶠ n in atTop, C * radius n * (radius n ^ ((371:ℝ)/192)) ^ (-(1:ℝ)/16) ≤
      k * radius n ^ ((1:ℝ)/128) := by
  have h : (-1) + ((-1)*((371:ℝ)/192)) * (-(1:ℝ)/16) < (-1) * ((1:ℝ)/128) := by
    norm_num
  filter_upwards [eventually_mul_sc_le h (C/k)] with n hn
  rw [div_mul_eq_mul_div,div_le_iff₀ hk] at hn
  rw [radius,sc_rpow,sc_rpow,sc_rpow,mul_assoc C,sc_mul,mul_comm k]
  exact hn

/-- The cost of the gain and of freezing the distribution in the
loss term is also below any fixed positive multiple of the signal. -/
theorem increment_small (C : ℝ) (hk : 0 < k) :
    ∀ᶠ n in atTop, C * radius n ≤ k * radius n ^ ((1:ℝ)/128) := by
  have h : (-1) < (-1) * ((1:ℝ)/128) := by norm_num
  filter_upwards [eventually_mul_sc_le h (C/k)] with n hn
  rw [div_mul_eq_mul_div,div_le_iff₀ hk] at hn
  rw [radius,sc_rpow,mul_comm k]
  exact hn

/-- The spatial derivative error in the total density absorbs at
most half of the free difference. This formulation uses only the
free density smoothness and the comparison in (6.2). -/
theorem GapAt.transfer_of_gradient (h : GapAt T H k) (hk : 0 < k) (hT : 0 < T)
    (hh : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (rho H t))
    (hf : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (rho F t))
    (hj : ∃ C > (0:ℝ), ∀ t ∈ Ico 0 T, ∀ x i,
      |fderiv ℝ (rho F t - Perturb.leading ε T t • rho H t) x (axis i)| ≤
        C * timeScale T t ^ (-(1:ℝ)/16)) :
    GapAt T F (k/2) := by
  obtain ⟨C,hC,hd⟩ := hj
  let K := ((1:ℝ)/2) ^ (-(1:ℝ)/16)
  filter_upwards [h,window_zero.eventually_lt_const hT,window_zero.eventually_lt_const zero_lt_one,
    attenuation_small (2*C*K) (half_pos hk)] with n hn ht₁ ht₂ hs t ht
  have hr := radius_pos n
  have hτ := Real.rpow_pos_of_pos hr ((371:ℝ)/192)
  have ht' : t ∈ Ico 0 T := ⟨by linarith only [ht.2,ht₁],by linarith only [ht.1,hτ]⟩
  have hl : 1 ≤ Perturb.leading ε T t :=
    Real.one_le_exp (div_nonneg (sub_nonneg.mpr ht'.2.le) (sq_nonneg _))
  have hp := mul_pos hk (Real.rpow_pos_of_pos hr ((1:ℝ)/128))
  have ha := (hn t ht).trans (le_mul_of_one_le_left (hp.le.trans (hn t ht)) hl)
  have hb := diff_lower hr.le (hf _ ht') (hh _ ht') (fun x => hd t ht' x 0)
  have hc := mul_le_mul_of_nonneg_left (scale_bound hτ ht₂.le ht)
    (show 0 ≤ 2*C*radius n by positivity)
  unfold K at hs
  linarith only [ha,hb,hc,hs]

/-- In particular the moment comparison for the perturbed gas is
sufficient to carry the gap to its full physical density. -/
theorem GapAt.transfer (h : GapAt T H k) (hk : 0 < k) (hT : 0 < T)
    (hh : ∀ t < T, ContDiff ℝ ∞ (rho H t)) (hj : Current.Output ε T u H F) :
    GapAt T F (k/2) :=
  h.transfer_of_gradient hk hT (fun t ht => hh t ht.2) hj.smooth hj.density

/-- On each late dyadic window, a lower bound of the printed order
for the time derivative forces a large second derivative at an endpoint. -/
theorem rate_of_windows_at (hT : 0 < T)
    (hs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (axisSlice F t))
    (he : ∀ᶠ n in atTop, ∀ t : ℝ,
      T-t ∈ Icc (radius n ^ ((371:ℝ)/192) / 2) (radius n ^ ((371:ℝ)/192)) →
      ∃ z : ℝ, k * radius n ^ ((1:ℝ)/128) ≤ z ∧
        HasDerivAt (secondSample F (radius n)) z t) :
    SecondDerivativeRateAt T F (k/4) := by
  filter_upwards [he, window_zero.eventually_lt_const hT] with n hn ht
  have hr := radius_pos n
  have hτ := Real.rpow_pos_of_pos hr ((371:ℝ)/192)
  obtain ⟨t,hw,hz⟩ := window_edge hτ hn
  have ht' : t ∈ Ioo 0 T := by
    rcases hw with hw|hw <;> constructor <;> linarith only [hw,ht,hτ]
  obtain ⟨x,hx,hu⟩ := central_derivative (hs t ht') hr
  refine ⟨t,ht',hw,x,hx,?_⟩
  unfold secondSample at hz
  rw [hu,abs_mul,abs_of_pos (pow_pos hr 2)] at hz
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  rw [mul_left_comm _ (k/4),rate_identity hr]
  exact le_trans (le_of_eq (by ring)) hz

end BoltzmannBlowup.Fluid.GaussianPulse
