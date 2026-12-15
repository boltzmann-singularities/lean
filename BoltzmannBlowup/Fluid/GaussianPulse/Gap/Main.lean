module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Series

/-!
# Concentration and dyadic difference for the literal Gaussian series

§6.2, `eq:diff`. For the two exponents in `eq:pulse`, the same shell argument
produces an explicit growth rate at the centre or a lower bound of order
$h^{1/128}$ on every sufficiently small dyadic window.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

variable {S : Packets} {ε : ℝ}

private theorem covering (N : ℕ) (T : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ n ≥ N, sc (n+1) (-(371:ℝ)/192) < T-t ∧
      T-t ≤ radius n ^ ((371:ℝ)/192) := by
  let W := fun n => sc n (-(371:ℝ)/192)
  have hm : Antitone W := by
    intro m n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold W
    rw [sc_add]
    exact mul_le_of_le_one_right (sc_nonneg _ _) (sc_le_one _ (by norm_num))
  have hw : T - W N < T := sub_lt_self _ (sc_pos _ _)
  have hz : Tendsto W atTop (𝓝 0) := tendsto_sc_zero (by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with t ht hτ
  have h : ∃ n, W n < T-t := (hz.eventually_lt_const (sub_pos.mpr ht)).exists
  have hi := Nat.find_spec h
  have hN : N < Nat.find h := lt_of_not_ge fun hle =>
    hi.not_ge ((by linarith only [hτ] : T-t ≤ W N).trans (hm hle))
  cases he : Nat.find h with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,by rwa [← he],?_⟩
    rw [radius,sc_rpow,neg_mul,one_mul,← neg_div]
    exact le_of_not_gt (Nat.find_min h (by omega))

/-- For $d=-1/256$ the density at the origin grows at least as fast as
$(T-t)^{-3/1484}$. This is the ratio of the density and time exponents. -/
theorem concentration_lower (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ N in atTop, ∀ᶠ t in 𝓝[<] T,
      c * (T-t)^(-(3:ℝ)/1484) ≤ rho (series ε T S (exponent false) N) t 0 := by
  obtain ⟨c,hc,h⟩ := Gap.series_floor hS hε T (exponent_upper false)
  refine ⟨c / sc 1 (1/256),div_pos hc (sc_pos _ _),?_⟩
  filter_upwards [h] with N hN
  filter_upwards [self_mem_nhdsWithin,covering N T] with t ht hτ
  obtain ⟨n,hn,hl,hu⟩ := hτ
  have hp := Real.rpow_le_rpow_of_nonpos (sc_pos _ _) hl.le
    (show -(3:ℝ)/1484 ≤ 0 by norm_num)
  rw [sc_rpow,show -(371:ℝ)/192 * (-(3:ℝ)/1484) = 1/256 by norm_num,sc_add] at hp
  refine (mul_le_mul_of_nonneg_left hp (div_pos hc (sc_pos 1 (1/256))).le).trans ?_
  refine le_trans ?_ (hN n hn t ht hu)
  rw [show -(exponent false) = 1/256 by norm_num [exponent]]
  have hk := sc_pos 1 (1/256)
  exact le_of_eq (by field_simp)

/-- Divergence of the Gaussian density at the centre in the concentrating case. -/
theorem concentration (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ N in atTop, Tendsto (fun t => rho (series ε T S (exponent false) N) t 0)
      (𝓝[<] T) atTop := by
  obtain ⟨c,hc,h⟩ := concentration_lower hS hε T
  have ht : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hs : Continuous (fun t => T-t) := by fun_prop
      simpa only [sub_self] using (hs.tendsto T).mono_left
        (nhdsWithin_le_nhds (s := Iio T))
    filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  have hr := (tendsto_rpow_neg_nhdsGT_zero (show -(3:ℝ)/1484 < 0 by norm_num)).comp ht
  filter_upwards [h] with N hN
  exact tendsto_atTop_mono' _ hN (hr.const_mul_atTop hc)

/-- For $d=1/128$, the difference of the exact series has the printed lower
bound on every sufficiently small dyadic window of exponent $371/192$. -/
theorem gap (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ N in atTop, ∀ᶠ k in atTop, ∀ t : ℝ,
      T-t ∈ Icc (radius k ^ ((371:ℝ)/192) / 2) (radius k ^ ((371:ℝ)/192)) →
        c * radius k ^ ((1:ℝ)/128) ≤
          Pulse.diff (radius k) (rho (series ε T S (exponent true) N) t) := by
  obtain ⟨c,hc,h⟩ := Gap.series_gap hS hε T
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  filter_upwards [eventually_ge_atTop N] with k hk t ht
  exact hN k hk t (sub_pos.mp ((half_pos
    (Real.rpow_pos_of_pos (radius_pos k) _)).trans_le ht.1)) ht.2

end BoltzmannBlowup.Fluid.GaussianPulse
