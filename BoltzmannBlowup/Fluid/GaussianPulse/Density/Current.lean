module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Flux
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Normal
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Spatial
public import BoltzmannBlowup.Fluid.GaussianPulse.Moments

/-!
# Normal convergence of the Gaussian current series

In `eq:free` displacement in physical space makes the Gaussian
small on bounded sets at fixed earlier times. It absorbs the extra
inverse radius and speed factors in the current as well as all
spatial derivative factors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {S : Packets} {d T t ε : ℝ} {n : ℕ}

namespace Density

/-- The scaled current of each admissible shell is smooth. -/
theorem shell_current_smooth (hn : (S.P n).K₀ ≤ speed n) (hε : 0 < ε)
    (d T t : ℝ) : ContDiff ℝ ∞ (current ε (shell ε T S d n) t) := by
  rw [show current ε (shell ε T S d n) t = fun x =>
    sc n 1 • flux (profile S d n) (clock T t n) (sc n 1 • x) from
    funext (current_shell hε T S d n t)]
  exact ((flux_smooth hn d (clock T t n)).comp
    (contDiff_const_smul (sc n 1))).const_smul (sc n 1)

/-- Scaling of an arbitrary spatial derivative of one current. -/
theorem shell_current_jet (hn : (S.P n).K₀ ≤ speed n) (hε : 0 < ε)
    (d T t : ℝ) (k : ℕ) (x : Vel) :
    ‖iteratedFDeriv ℝ k (current ε (shell ε T S d n) t) x‖ =
      sc n (1+k) * ‖iteratedFDeriv ℝ k (flux (profile S d n) (clock T t n)) (sc n 1 • x)‖ := by
  have hm : ContDiff ℝ k (flux (profile S d n) (clock T t n)) :=
    (flux_smooth hn d _).of_le (by simp)
  have hs : ContDiff ℝ k (fun x : Vel => flux (profile S d n) (clock T t n) (sc n 1 • x)) :=
    hm.comp (contDiff_const_smul (sc n 1))
  rw [show current ε (shell ε T S d n) t = fun x =>
    sc n 1 • flux (profile S d n) (clock T t n) (sc n 1 • x) from
    funext (current_shell hε T S d n t),iteratedFDeriv_const_smul_apply' hs.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hm, norm_smul_of_nonneg (sc_nonneg n 1),
    norm_smul_of_nonneg (pow_nonneg (sc_nonneg n 1) k),← mul_assoc,sc_pow,one_mul,sc_mul]

/-- The Gaussian absorbs the current scale and all derivative factors
uniformly on each bounded spatial ball at every fixed earlier time. -/
theorem SpatialBounds.current_decay (h : SpatialBounds S d) (hε : 0 < ε)
    (ht : t < T) (k : ℕ) (R : ℝ) : ∀ᶠ n in atTop, ∀ x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (current ε (shell ε T S d n) t) x‖ ≤ radius n := by
  obtain ⟨C,hC,hb⟩ := h.flux k
  filter_upwards [admissible S,hb,eventual_decay C (1+k+(-d)+speedPower),
    eventual_exponential ht R] with n hn hu hdec he x hx
  have hk := hu (clock T t n) (sc n 1 • x) (Real.exp (-(sc n 1))) (by positivity)
    (fun z => he x z hx)
  have hw : bracket (sc n 1 • x) ^ (-2:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (one_le_bracket (sc n 1 • x)) (by norm_num : (-2:ℝ) ≤ 0)
  have hp := sc_pos n (-d)
  have hv := speed_pos n
  rw [shell_current_jet hn hε]
  refine (mul_le_mul_of_nonneg_left (hk.trans
    (mul_le_of_le_one_right (by positivity) hw)) (sc_nonneg _ _)).trans ?_
  refine le_trans (le_of_eq ?_) hdec
  rw [speed,← sc_mul n _ speedPower,← sc_mul n _ (-d)]
  ring

end Density

/-- The spatial profile bounds for the two parts of the Gaussian pulse
hold at every order on the slow diagonal. -/
theorem density_bounds (hS : Slow S) (hd : d ≤ 1/128) : Density.SpatialBounds S d :=
  profile_spatial hS hd

/-- All sufficiently late tails of the physical current converge
normally on each bounded spatial set before focusing. -/
theorem current_normal (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t < T, Density.Normal
      (fun j => current ε (shell ε T S (exponent b) (N+j)) t) := by
  have hb := density_bounds hS (exponent_upper b)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (admissible S)
  filter_upwards [eventually_ge_atTop N] with m hm t ht
  refine Density.normal_of_eventually (fun j => Density.shell_current_smooth
    (hN _ (hm.trans (Nat.le_add_right m j))) hε _ _ _) (fun k R => ?_)
  have hl : Tendsto (fun j => m+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j m) tendsto_id
  filter_upwards [hl.eventually (hb.current_decay hε ht k R)] with j hj x hx
  refine (hj x hx).trans ?_
  rw [radius,radius,sc_add]
  exact mul_le_of_le_one_left (sc_nonneg _ _) (sc_le_one _ (by norm_num))

/-- The physical current is smooth and its derivative is the sum of
the corresponding derivatives of the individual Gaussian shells. -/
theorem current_smooth (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t < T,
      ContDiff ℝ ∞ (current ε (series ε T S (exponent b) N) t) ∧
      ∀ x, HasSum (fun j => fderiv ℝ (current ε (shell ε T S (exponent b) (N+j)) t) x)
        (fderiv ℝ (current ε (series ε T S (exponent b) N) t) x) := by
  filter_upwards [current_normal hS hε T b,current_series hS hε T (exponent_upper b)]
    with N hN hs t ht
  have hn := hN t ht
  rw [show current ε (series ε T S (exponent b) N) t =
    (fun x => ∑' j, current ε (shell ε T S (exponent b) (N+j)) t x) from
    funext fun x => (hs t ht x).tsum_eq.symm]
  refine ⟨hn.contDiff,fun x => ?_⟩
  rw [(hn.hasFDerivAt x).fderiv]
  exact (hn.derivative.summable x).hasSum

end BoltzmannBlowup.Fluid.GaussianPulse
