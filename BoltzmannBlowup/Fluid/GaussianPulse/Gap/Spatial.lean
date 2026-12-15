module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Dyadic
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Trace
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Spatial
public import BoltzmannBlowup.Fluid.Pulse.Slope

/-!
# Optimal spatial Hölder upper bound for the Gaussian density

§6.2, `eq:diff`. At positive density exponent $d$, individual dyadic terms are
bounded by $Cr_n^d$ and have gradient bounded by $Cr_n^{d-1}$. Balancing
the two estimates gives a spatial Hölder bound of order $d$, uniformly in
time and in the starting shell, including at the terminal trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Density

variable {S : Packets} {ε d : ℝ}

private theorem uniform_jet (h : SpatialBounds S d) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ T t x,
      ‖iteratedFDeriv ℝ k (term S d T t n) x‖ ≤ C * sc n ((k:ℝ)-d) := by
  obtain ⟨C,hC,hc⟩ := h.term_rate k
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with n hn T t x
  exact (hn T t x).trans (mul_le_of_le_one_right (mul_nonneg hC.le (sc_nonneg _ _))
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)))

/-- Global spatial Hölder estimate at the critical density exponent,
valid up to and including the continuous trace. -/
theorem density_holder (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : 0 < d)
    (hu : d ≤ 1/128) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ (t : ℝ) (x y : Vel),
      |rho (series ε T S d N) t x - rho (series ε T S d N) t y| ≤ C * ‖x-y‖ ^ d := by
  have h : SpatialBounds S d := profile_spatial hS hu
  obtain ⟨A,hA,ha⟩ := uniform_jet h 1
  obtain ⟨B,hB,hb⟩ := uniform_jet h 0
  obtain ⟨C,hC,hc⟩ := Gap.geometric hd (hu.trans_lt (show (1:ℝ)/128 < 1 by norm_num)) hA
    (mul_pos (show (0:ℝ) < 2 by norm_num) hB)
  refine ⟨C,hC,?_⟩
  filter_upwards [h.trace hS hε hd hu T, eventually_forall_ge_atTop.mpr
    ((admissible S).and (ha.and hb))] with N hsum hN t x y
  by_cases hx : x = y
  · rw [hx,sub_self,abs_zero]
    positivity
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hv := hc N hr ((hsum.2 t x).sub (hsum.2 t y))
  rw [div_one] at hv
  apply hv
  · intro i
    obtain ⟨hk,h₁,_⟩ := hN (N+i) (Nat.le_add_right _ _)
    have hm (z : Vel) : ‖fderiv ℝ (term S d T t (N+i)) z‖ ≤ A * sc (N+i) (1-d) := by
      simpa only [norm_iteratedFDeriv_one,Nat.cast_one] using h₁ T t z
    rw [mul_right_comm]
    exact variation_le (term_smooth hk _ _ _) hm x y
  · intro i
    have hm (z : Vel) : |term S d T t (N+i) z| ≤ B * sc (N+i) (-d) := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,zero_sub] using
        (hN _ (Nat.le_add_right N i)).2.2 T t z
    rw [mul_assoc,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hm x) (hm y))

/-- An upper bound of exactly the same order as the lower bound in `eq:diff`,
even for non-dyadic increments and the terminal trace. -/
theorem gap_upper (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ t h : ℝ,
      |Pulse.diff h (rho (series ε T S (exponent true) N) t)| ≤ C * |h| ^ ((1:ℝ)/128) := by
  obtain ⟨A,hA,ha⟩ := density_holder hS hε T
    (show 0 < exponent true by norm_num [exponent]) (exponent_upper true)
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [ha] with N hN t h
  have hl := hN t 0 (h • axis 0)
  have hr := hN t 0 (-(h • axis 0))
  simp only [zero_sub,norm_neg,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,exponent,
    ite_true] at hl hr
  let f := rho (series ε T S (exponent true) N) t
  rw [show Pulse.diff h f = (f 0 - f (h • axis 0)) + (f 0 - f (-(h • axis 0))) by
    rw [Pulse.diff]; ring, mul_assoc, two_mul]
  exact (abs_add_le _ _).trans (add_le_add hl hr)

end BoltzmannBlowup.Fluid.GaussianPulse
