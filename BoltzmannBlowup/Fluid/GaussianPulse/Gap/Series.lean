module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Mass
public import BoltzmannBlowup.Fluid.GaussianPulse.Moments

/-!
# The Gaussian lower bounds after summing the shells

§6.2, `eq:diff`. A single matching shell suffices. Positivity at the centre and
positivity of the charged increments allow it to be retained after taking
the infinite sum. The travel estimate uses the exact powers of the
Gaussian construction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse

variable {S : Packets} {ε T t d : ℝ} {n : ℕ}

/-- Maximum travel of the matching shell before the end of the time window. -/
theorem travel (ht : t < T) (hτ : T-t ≤ radius n ^ ((371:ℝ)/192)) :
    0 ≤ clock T t n * speed n ∧ clock T t n * speed n ≤ axialScale n := by
  rw [clock]
  refine ⟨mul_nonneg (mul_nonneg (sc_nonneg _ _) (sub_nonneg.mpr ht.le))
    (speed_pos n).le,?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (sc_nonneg n 2))
    (speed_pos n).le).trans_eq ?_
  rw [radius, sc_rpow, speed, sc_mul, sc_mul, axialScale]
  norm_num [speedPower,β]

/-- The density at a given radius on a short flight dominates one shell.
The lower constant works for every sufficiently late starting index. -/
theorem series_floor (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∃ c > (0:ℝ), ∀ᶠ N in atTop, ∀ n ≥ N, ∀ t < T, T-t ≤ radius n ^ ((371:ℝ)/192) →
      c * sc n (-d) ≤ rho (series ε T S d N) t 0 := by
  obtain ⟨c,hc,h⟩ := mass_floor hS hd
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h, rho_series hS hε T hd]
    with N hN hm n hn t ht hτ
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨hL,hu⟩ := travel ht hτ
  have hs := hm t ht 0
  simp_rw [smul_zero] at hs
  refine ((hN _ hn _).2 hL hu).trans ?_
  exact (hs.summable.le_tsum j (fun i _ => (hN _ (Nat.le_add_right _ i) _).1)).trans_eq
    hs.tsum_eq

private theorem costs (N : ℕ) (x : Vel) :
    HasSum (fun j => budget * modulus ‖x‖ * freezeRate (N+j))
      (budget * (∑' j, freezeRate j) * modulus ‖x‖ * freezeRate N) := by
  have he (j : ℕ) : freezeRate (N+j) = freezeRate N * freezeRate j := sc_add _ _ _
  simp_rw [he]
  rw [show budget * (∑' j, freezeRate j) * modulus ‖x‖ * freezeRate N =
    budget * modulus ‖x‖ * (freezeRate N * (∑' j, freezeRate j)) by ring]
  exact (freezeRate_sum.hasSum.mul_left _).mul_left _

/-- The one-sided density drop across any matched shell, up to a single
modulus error independent of the cutoff. -/
theorem series_drop (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ n ≥ N, ∀ t < T,
      T-t ≤ radius n ^ ((371:ℝ)/192) → ∀ x : Vel, Apart (sc n 1 • x) →
        c * sc n (-(exponent true)) ≤
          rho (series ε T S (exponent true) N) t 0 -
            rho (series ε T S (exponent true) N) t x + C * modulus ‖x‖ := by
  obtain ⟨c,hc,h⟩ := adjusted_floor hS
  let C := budget * ∑' j, freezeRate j
  have hC : 0 ≤ C := mul_nonneg (by unfold budget; positivity)
    (tsum_nonneg fun _ => (freezeRate_pos _).le)
  refine ⟨c,C,hc,?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h, rho_series hS hε T (exponent_upper true)]
    with N hN hm n hn t ht hτ x hx
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨hL,hu⟩ := travel ht hτ
  have hs₀ := hm t ht 0
  simp_rw [smul_zero] at hs₀
  have hs : HasSum (fun i => adjusted S (N+i) (clock T t (N+i)) x)
      (rho (series ε T S (exponent true) N) t 0 -
        rho (series ε T S (exponent true) N) t x + C * modulus ‖x‖ * freezeRate N) :=
    (hs₀.sub (hm t ht x)).add (costs N x)
  refine ((hN _ hn _ _).2 hL hu hx).trans ?_
  refine ((hs.summable.le_tsum j (fun i _ => (hN _ (Nat.le_add_right _ i) _ _).1)).trans_eq
    hs.tsum_eq).trans ?_
  exact add_le_add_right (mul_le_of_le_one_right
    (mul_nonneg hC (modulus_nonneg (norm_nonneg _))) (sc_le_one _ (by norm_num))) _

/-- At the dyadic radius, the common error is little-oh of the main drop. -/
theorem modulus_small {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n in atTop, 2*C * modulus (radius n) ≤ c * sc n (-(exponent true)) := by
  have h : (-1)*(1/120) < -(exponent true) := by norm_num [exponent]
  filter_upwards [eventually_mul_sc_le h (2*C/c)] with n hn
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hn
  rw [modulus, radius, sc_rpow, mul_comm c]
  exact hn

/-- Both one-sided drops together give the dyadic density gap all the
way from the beginning of the window until the focusing time. -/
theorem series_gap (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ N in atTop, ∀ n ≥ N, ∀ t < T, T-t ≤ radius n ^ ((371:ℝ)/192) →
      c * radius n ^ ((1:ℝ)/128) ≤
        Pulse.diff (radius n) (rho (series ε T S (exponent true) N) t) := by
  obtain ⟨c,C,hc,h⟩ := series_drop hS hε T
  refine ⟨c,hc,?_⟩
  filter_upwards [h, eventually_forall_ge_atTop.mpr (modulus_small hc C)]
    with N hN hm n hn t ht hτ
  obtain ⟨hp,hq⟩ := apart_points n
  have hu := hN n hn t ht hτ _ hp
  have hv := hN n hn t ht hτ _ hq
  rw [norm_neg] at hv
  rw [norm_smul_of_nonneg (radius_pos _).le, axis_norm, mul_one] at hu hv
  have he : radius n ^ ((1:ℝ)/128) = sc n (-(exponent true)) := by
    rw [radius, sc_rpow]
    norm_num [exponent]
  rw [he, Pulse.diff]
  linarith only [hu,hv,hm n hn]

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
