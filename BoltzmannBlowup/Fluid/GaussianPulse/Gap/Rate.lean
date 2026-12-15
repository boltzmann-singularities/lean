module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Dyadic
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Flight

/-!
# The exact concentration exponent for the Gaussian density

§6.2, `eq:diff`. Multiplication by the remaining time converts both upper bounds for
the concentrating branch of `eq:pulse` into a single geometric sum with a
positive exponent. Dividing by time recovers the sharp growth rate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

variable {S : Packets} {ε : ℝ}

/-- For negative density exponent $d$ in the prescribed range, the density
at the origin is bounded by the power with exponent $d/(371/192)$. -/
theorem center_upper (hS : Slow S) (hε : 0 < ε) (T : ℝ)
    {d : ℝ} (hd : -(371:ℝ)/192 < d) (hu : d < 0) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ t < T,
      |rho (series ε T S d N) t 0| ≤ C * (T-t)^(d/(371/192)) := by
  let a : ℝ := 371/192
  have ha : 0 < a := by norm_num [a]
  have hlow : 0 < a+d := by unfold a; linarith
  have hhigh : a+d < a := by linarith
  have hsmall : d ≤ 1/128 := hu.le.trans (by norm_num)
  obtain ⟨A,hA,ha'⟩ := Gap.flight_bounds hS hsmall
  obtain ⟨C,hC,hc⟩ := Gap.geometric hlow hhigh hA hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr ha',rho_series hS hε T hsmall]
    with N hN hs t ht
  have hτ := sub_pos.mpr ht
  have hm := hs t ht 0
  simp_rw [smul_zero] at hm
  have hk (i : ℕ) := hN _ (Nat.le_add_right N i) T t ht
  have he : (a+d) / a = 1 + d / a := by rw [add_div,div_self ha.ne']
  have h := hc N hτ (hm.mul_left (T-t)) (fun i => by
    rw [abs_mul,abs_of_pos hτ,show a-(a+d) = -d by ring,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk i).1 hτ.le)
    (fun i => by
      rw [abs_mul,abs_of_pos hτ]
      exact (hk i).2)
  rw [abs_mul,abs_of_pos hτ,he,Real.rpow_add hτ,Real.rpow_one,mul_left_comm C] at h
  exact (mul_le_mul_iff_right₀ hτ).mp h

/-- The concentration estimate of `GaussianPulse.concentration_lower` has
the optimal exponent, with the upper bound holding for every $t<T$. -/
theorem concentration_upper (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ t < T,
      |rho (series ε T S (exponent false) N) t 0| ≤ C * (T-t)^(-(3:ℝ)/1484) := by
  have h := center_upper hS hε T (d := exponent false)
    (by norm_num [exponent]) (by norm_num [exponent])
  rwa [show exponent false / (371/192) = -(3:ℝ)/1484 by norm_num [exponent]] at h

/-- Two-sided physical growth rate of the free concentrating density at
the origin. Both constants are uniform in the first shell. -/
theorem concentration_rate (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N in atTop, ∀ᶠ t in 𝓝[<] T,
      c * (T-t)^(-(3:ℝ)/1484) ≤ rho (series ε T S (exponent false) N) t 0 ∧
      rho (series ε T S (exponent false) N) t 0 ≤ C * (T-t)^(-(3:ℝ)/1484) := by
  obtain ⟨c,hc,h⟩ := concentration_lower hS hε T
  obtain ⟨C,hC,H⟩ := concentration_upper hS hε T
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,H] with N hN HN
  filter_upwards [hN,self_mem_nhdsWithin] with t hl ht
  exact ⟨hl,(le_abs_self _).trans (HN t ht)⟩

end BoltzmannBlowup.Fluid.GaussianPulse
