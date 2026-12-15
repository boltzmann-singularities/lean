module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Angular
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Normal
public import BoltzmannBlowup.Fluid.Pulse.DensityLp

/-!
# Termwise derivatives of the Gaussian density

Section 6.2 (`sec:conclude`) differentiates the density after spatial
recentering. The local series for `eq:pulse` converges normally at fixed
earlier time and its derivatives can be evaluated term by term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {d T t : ℝ} {N n : ℕ} {H : Gas}

/-- Spatial derivative of one recentered shell with respect to the
new spatial coordinate, in the direction of the $i$th basis vector. -/
def slope (S : Packets) (d T : ℝ) (i : Fin 3) (t : ℝ) (n : ℕ) (x : Vel) : ℝ :=
  fderiv ℝ (term S d T t n) (ell T t • x) (ell T t • axis i)

/-- Smooth recentered shells have continuous partial derivatives. -/
theorem slope_continuous (hs : ContDiff ℝ ∞ (term S d T t n)) (i : Fin 3) :
    Continuous (slope S d T i t n) :=
  ((hs.continuous_fderiv (by simp)).comp (show Continuous
    (fun x : Vel => ell T t • x) by fun_prop)).clm_apply (continuous_const (y := ell T t • axis i))

/-- A convergent series representing the density including its smooth
spatial representatives on every earlier time slice. -/
structure Represents (S : Packets) (d T : ℝ) (N : ℕ) (H : Gas) : Prop where
  /-- Sum of the physical mass terms. -/
  sum : ∀ t < T, ∀ x, HasSum (fun j => term S d T t (N+j) x) (rho H t x)
  /-- Normal convergence on spatial balls. -/
  normal : ∀ t < T, Normal (fun j => term S d T t (N+j))

/-- All sufficiently late tails converge normally on every earlier slice. -/
theorem SpatialBounds.normal (h : SpatialBounds S d) (T : ℝ) :
    ∀ᶠ N in atTop, ∀ t < T, Normal (fun j => term S d T t (N+j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (admissible S)
  filter_upwards [eventually_ge_atTop N] with m hm t ht
  refine normal_of_eventually (fun j => term_smooth (hN _ (hm.trans (Nat.le_add_right m j)))
    d T t) (fun k R => ?_)
  have hl : Tendsto (fun j => m+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j m) tendsto_id
  filter_upwards [hl.eventually (h.term_decay ht k R)] with j hj x hx
  refine (hj x hx).trans ?_
  rw [radius,radius,sc_add]
  exact mul_le_of_le_one_left (sc_nonneg _ _) (sc_le_one _ (by norm_num))

/-- The spatial density is smooth before the focusing time. -/
theorem Represents.smooth (h : Represents S d T N H) (ht : t < T) :
    ContDiff ℝ ∞ (rho H t) := by
  rw [show rho H t = (fun x => ∑' j, term S d T t (N+j) x) from
    funext fun x => (h.sum t ht x).tsum_eq.symm]
  exact (h.normal t ht).contDiff

/-- The recentered derivative is the convergent sum of the recentered
derivatives of individual terms. -/
theorem Represents.gradient (h : Represents S d T N H) (ht : t < T)
    (i : Fin 3) (x : Vel) :
    HasSum (fun j => slope S d T i t (N+j) x) (rescaledDensityDerivative T H i t x) := by
  have hn := h.normal t ht
  have hd := hn.hasFDerivAt (ell T t • x)
  rw [show (fun y => ∑' j, term S d T t (N+j) y) = rho H t from
    funext fun y => (h.sum t ht y).tsum_eq] at hd
  have hc := hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (ell T t))
  change HasSum _ (fderiv ℝ (rho H t ∘ fun y => ell T t • y) x (axis i))
  rw [hc.fderiv]
  exact (hn.derivative.summable (ell T t • x)).hasSum.map
    (ContinuousLinearMap.apply ℝ ℝ (ell T t • axis i)) (by fun_prop)

/-- Uniform pointwise estimate after spatial recentering. -/
theorem SpatialBounds.slope_rate (h : SpatialBounds S d) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ {T t : ℝ}, t < T → ∀ i x,
      ‖slope S d T i t n x‖ ≤ C * sc n (-d) * densityScale T t n *
        bracket (densityScale T t n • x) ^ (-2:ℝ) := by
  obtain ⟨C,hC,hu⟩ := h.term_rate 1
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with n hn T t ht i x
  have hk := hn T t (ell T t • x)
  rw [norm_iteratedFDeriv_one,smul_smul,Nat.cast_one,sub_eq_add_neg,← sc_mul] at hk
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul_of_nonneg (ell_pos ht).le,axis_norm,mul_one]
  exact (mul_le_mul_of_nonneg_right hk (ell_pos ht).le).trans_eq (by unfold densityScale; ring)

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
