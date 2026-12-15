module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Spatial
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Main

/-!
# Axis estimates between the dyadic radii

§6.2, `eq:diff`. The first shell no wider than a given step has at least the
transverse displacement used for `eq:diff`. This gives a continuous range
of lower estimates on a slightly shorter time interval and up to the
terminal trace by continuity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse Lift Density

variable {S : Packets} {ε T t h : ℝ} {n : ℕ}

private theorem at_least (hh : radius n ≤ |h|) : Apart (sc n 1 • (h • axis 0)) := by
  have he : Apart (axis 0) := by
    simpa only [smul_smul,radius,sc_mul,add_neg_cancel,sc_zero,one_smul] using
      (apart_points n).1
  have hh' : 1 ≤ ‖sc n 1 * h‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sc_pos _ _), ← radius_inv, ← div_eq_inv_mul]
    exact (one_le_div (radius_pos _)).mpr hh
  intro w hw
  rw [smul_smul, transverse_smul_right, norm_smul]
  exact (he w hw).trans (le_mul_of_one_le_left (norm_nonneg _) hh')

private theorem matched (N : ℕ) (hp : 0 < |h|) (hh : |h| ≤ radius N) :
    ∃ n ≥ N, radius n ≤ |h| ∧ |h| ≤ 2 * radius n := by
  have hz : Tendsto radius atTop (𝓝 0) := tendsto_sc_zero (by norm_num)
  have hx : ∃ i : ℕ, radius i < |h| := (hz.eventually_lt_const hp).exists
  have hi := Nat.find_spec hx
  have hb : N < Nat.find hx := by
    by_contra! hu
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hu
    have h₀ : radius N ≤ radius (Nat.find hx) := by
      rw [hm,radius,radius,sc_add]
      exact mul_le_of_le_one_right (sc_nonneg _ _) (sc_le_one _ (by norm_num))
    exact hi.not_ge (hh.trans h₀)
  refine ⟨_,hb.le,hi.le,?_⟩
  cases he : Nat.find hx with
  | zero => omega
  | succ k =>
    have hk : |h| ≤ radius k := le_of_not_gt (Nat.find_min hx (by omega))
    refine hk.trans_eq ?_
    rw [radius,radius,sc_add,← sc_inv 1,sc_one]
    ring

private theorem compare {b : ℝ} (hb : 0 ≤ b) (hh : |h| ≤ 2 * radius n) :
    |h| ^ b ≤ (2:ℝ)^b * sc n (-b) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) hh hb).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (radius_pos _).le,radius,sc_rpow,neg_one_mul]

/-- The charged lower bound survives at every sufficiently small step,
for the whole terminal interval of length $(|h|/2)^{371/192}$. -/
theorem axis_before (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ N in atTop, ∀ h : ℝ, 0 < |h| → |h| ≤ radius N →
      ∀ t < T, T-t ≤ (|h|/2)^((371:ℝ)/192) →
        c * |h|^((1:ℝ)/128) ≤ rho (series ε T S (exponent true) N) t 0 -
          rho (series ε T S (exponent true) N) t (h • axis 0) := by
  obtain ⟨c,C,hc,hc'⟩ := series_drop hS hε T
  let m := (2:ℝ)^((1:ℝ)/120)
  let a := (2:ℝ)^((1:ℝ)/128)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨c / (2*a),by positivity,?_⟩
  filter_upwards [hc',eventually_forall_ge_atTop.mpr (modulus_small hc (|C| * m))]
    with N hN hm h hp hh t ht hτ
  obtain ⟨n,hn,hl,hu⟩ := matched N hp hh
  have he := hN n hn t ht (hτ.trans (Real.rpow_le_rpow (by positivity)
    (show |h|/2 ≤ radius n by linarith only [hu]) (by norm_num))) _ (at_least hl)
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at he
  have hv : modulus |h| ≤ m * modulus (radius n) := by
    unfold modulus m
    rw [radius, sc_rpow,neg_one_mul]
    exact compare (by norm_num) hu
  have hc₁ : 2 * C * modulus |h| ≤ c * sc n (-(exponent true)) := by
    refine le_trans ?_ (hm n hn)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num : 0 ≤ (2:ℝ)))
      hv (modulus_nonneg hp.le) (by positivity)).trans_eq ?_
    ring
  have hv' : |h| ^ ((1:ℝ)/128) ≤ a * sc n (-(exponent true)) := by
    rw [show exponent true = 1/128 by norm_num [exponent]]
    exact compare (by norm_num) hu
  refine (mul_le_mul_of_nonneg_left hv' (show 0 ≤ c / (2*a) by positivity)).trans ?_
  rw [show c / (2*a) * (a * sc n (-(exponent true))) =
      c * sc n (-(exponent true)) / 2 by field_simp]
  linarith only [he,hc₁]

/-- Extend any uniform lower bound on a left time window to its right endpoint. -/
theorem extend {f : ℝ → ℝ} {r c : ℝ} (hf : Continuous f) (hr : 0 < r)
    (h : ∀ t < T, T-t ≤ r → c ≤ f t) (ht : t ≤ T) (hu : T-t ≤ r) : c ≤ f t := by
  rcases ht.eq_or_lt with rfl | ht
  · refine ge_of_tendsto ((hf.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    have hp : t - r < t := sub_lt_self _ hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)]
      with s hs hs'
    exact h s hs (by linarith only [hs'])
  exact h t ht hu

private theorem continuous_fixed {g : ℝ → Vel → ℝ}
    (h : Continuous (Function.uncurry g)) (x : Vel) : Continuous (fun t => g t x) :=
  h.comp (show Continuous (fun t : ℝ => (t,x)) by fun_prop)

/-- With positive density exponent the time traces are continuous at every
fixed spatial point. -/
theorem continuous_center (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ N in atTop, ∀ x, Continuous (fun t => rho (series ε T S (exponent true) N) t x) := by
  have hs : SpatialBounds S (exponent true) := profile_spatial hS (exponent_upper true)
  filter_upwards [hs.trace hS hε (by norm_num [exponent]) (exponent_upper true) T] with N hN
  exact continuous_fixed (g := rho (series ε T S (exponent true) N)) hN.1

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
