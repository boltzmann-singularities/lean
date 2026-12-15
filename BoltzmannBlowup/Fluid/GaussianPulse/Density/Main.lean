module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Trace
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Current

/-!
# Density convergence of the original Gaussian series

In the bounded branch of `sec:conclude` the recentered density converges
locally uniformly and in $W^{1,3}$ to the terminal centre value.
The angular estimate and all physical radius exponents are retained.
Before focusing both branches have smooth spatial densities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {S : Packets} {ε d : ℝ}

/-- After the velocity integral, the tails converge normally on
compact spatial sets at every fixed earlier time. -/
theorem density_representation (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∀ᶠ N in atTop, Density.Represents S d T N (series ε T S d N) := by
  filter_upwards [rho_series hS hε T hd,(density_bounds hS hd).normal T] with N hu hn
  exact ⟨hu,hn⟩

/-- Smoothness of the physical density of the printed Gaussian series
before focusing, for both density exponents. -/
theorem rho_smooth (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t < T, ContDiff ℝ ∞ (rho (series ε T S (exponent b) N) t) := by
  filter_upwards [density_representation hS hε T (exponent_upper b)] with N hN t ht
  exact hN.smooth ht

/-- The pointwise density-gradient envelope of §6.2 in terms of the
physical radius, with no losses in the exponent. -/
theorem density_shell_gradient (hS : Slow S) (hd : d ≤ 1/128) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ {ε : ℝ}, 0 < ε → ∀ T t x,
      ‖fderiv ℝ (rho (shell ε T S d n) t) x‖ ≤
        C * radius n ^ (d-1) * bracket ((radius n)⁻¹ • x) ^ (-2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := (density_bounds hS hd).shell_gradient
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with n hn ε hε T t x
  rw [radius_inv, radius, sc_rpow, show -1 * (d-1) = 1-d by ring]
  exact hn hε T t x

/-- The global critical norm of the gradient tail is of order $r_N^d$
uniformly over all earlier times. -/
theorem density_gradient_global (hS : Slow S) (hε : 0 < ε) (T : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1/128) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ t < T,
      MemLp (fderiv ℝ (rho (series ε T S d N) t)) 3 volume ∧
      (eLpNorm (fderiv ℝ (rho (series ε T S d N) t)) 3 volume).toReal ≤ C * radius N ^ d := by
  obtain ⟨C,hC,hb⟩ := (density_bounds hS hd').global hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,density_representation hS hε T hd'] with N hn hs t ht
  rw [radius,sc_rpow,neg_one_mul]
  exact hn hs t ht

/-- The spatial velocity integral is jointly continuous up to and
across the focusing time in the bounded branch. -/
theorem density_continuous (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ N in atTop, Continuous (Function.uncurry (rho (series ε T S (exponent true) N))) := by
  have hd : 0 < exponent true := by norm_num [exponent]
  have hb := density_bounds hS (exponent_upper true)
  filter_upwards [hb.trace hS hε hd (exponent_upper true) T] with N hN
  exact hN.1

/-- Local uniform and local $L^3$ convergence of the recentered density
values to their terminal central value for the bounded pulse. -/
theorem density_values (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ N in atTop, let H := series ε T S (exponent true) N; ∀ R : ℝ,
      TendstoUniformlyOn (fun t x => rho H t (ell T t • x))
        (fun _ => rho H T 0) (𝓝[<] T) (Metric.ball 0 R) ∧
      (∀ t, MemLp (fun x => rho H t (ell T t • x) - rho H T 0)
        3 (volume.restrict (Metric.ball 0 R))) ∧
      Tendsto (fun t => (eLpNorm (fun x => rho H t (ell T t • x) - rho H T 0)
        3 (volume.restrict (Metric.ball 0 R))).toReal) (𝓝[<] T) (𝓝 0) := by
  filter_upwards [density_continuous hS hε T] with N hn
  exact fun R => ⟨Density.recentered_uniform hn T R,Density.recentered_values hn T R⟩

/-- The recentered density derivatives of the bounded Gaussian pulse
converge to zero in $L^3$ on each ball, as needed in §6.2. -/
theorem density_gradient (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ N in atTop, ∀ i : Fin 3, ∀ R : ℝ,
    (∀ t < T, MemLp (rescaledDensityDerivative T (series ε T S (exponent true) N) i t)
      3 (volume.restrict (Metric.ball 0 R))) ∧
    Tendsto (fun t => (eLpNorm
      (rescaledDensityDerivative T (series ε T S (exponent true) N) i t)
      3 (volume.restrict (Metric.ball 0 R))).toReal) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := (density_bounds hS (exponent_upper true)).estimate
  filter_upwards [hc,density_representation hS hε T (exponent_upper true)] with N hN h
  exact h.limit (by norm_num [exponent]) hN

end BoltzmannBlowup.Fluid.GaussianPulse
