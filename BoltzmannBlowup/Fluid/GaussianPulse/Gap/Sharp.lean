module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Axis
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Rate

/-!
# Two-sided Gaussian density estimates and the terminal cusp

§6.2, `eq:diff`. For the positive density exponent, `eq:diff` is sharp. A one-sided
drop of the same order persists at the terminal trace along the first
coordinate axis for every sufficiently small real step of either sign.
For the negative exponent see `concentration_rate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

variable {S : Packets} {ε : ℝ}

private theorem continuous_diff {g : ℝ → Vel → ℝ}
    (h : ∀ x, Continuous (fun t => g t x)) (r : ℝ) :
    Continuous (fun t => Pulse.diff r (g t)) :=
  ((continuous_const.mul (h 0)).sub (h (r • axis 0))).sub (h (-(r • axis 0)))

/-- Sharp order of the second difference at every late dyadic step, on a
time interval extending to the terminal trace. -/
theorem gap_rate (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N in atTop, ∀ k ≥ N, ∀ t ≤ T,
      T-t ≤ radius k ^ ((371:ℝ)/192) →
      c * radius k ^ ((1:ℝ)/128) ≤ Pulse.diff (radius k)
        (rho (series ε T S (exponent true) N) t) ∧
      Pulse.diff (radius k) (rho (series ε T S (exponent true) N) t) ≤
        C * radius k ^ ((1:ℝ)/128) := by
  obtain ⟨c,hc,h⟩ := Gap.series_gap hS hε T
  obtain ⟨C,hC,H⟩ := gap_upper hS hε T
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,H,Gap.continuous_center hS hε T] with N hN HN hf k hk t ht hτ
  refine ⟨Gap.extend (f := fun t => Pulse.diff (radius k)
      (rho (series ε T S (exponent true) N) t)) (continuous_diff (g := rho (series ε T S (exponent true) N))
    hf (radius k)) (Real.rpow_pos_of_pos (radius_pos k) _) (hN k hk) ht hτ,?_⟩
  simpa only [abs_of_pos (radius_pos k)] using (le_abs_self _).trans (HN t (radius k))

/-- Sharp one-sided density cusp of the terminal trace, with the same
bounds on a short time window before the focus. No restriction to dyadic
increments is needed here. -/
theorem axis_cusp (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N in atTop, ∀ h : ℝ, 0 < |h| → |h| ≤ radius N →
      ∀ t ≤ T, T-t ≤ (|h|/2)^((371:ℝ)/192) →
      c * |h|^((1:ℝ)/128) ≤ rho (series ε T S (exponent true) N) t 0 -
        rho (series ε T S (exponent true) N) t (h • axis 0) ∧
      rho (series ε T S (exponent true) N) t 0 -
        rho (series ε T S (exponent true) N) t (h • axis 0) ≤ C * |h|^((1:ℝ)/128) := by
  obtain ⟨c,hc,h⟩ := Gap.axis_before hS hε T
  obtain ⟨C,hC,H⟩ := density_holder hS hε T
    (show 0 < exponent true by norm_num [exponent]) (exponent_upper true)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,H,Gap.continuous_center hS hε T] with N hN HN hf r hr hu t ht hτ
  refine ⟨Gap.extend (f := fun t => rho (series ε T S (exponent true) N) t 0 -
      rho (series ε T S (exponent true) N) t (r • axis 0)) ((hf 0).sub (hf (r • axis 0))) (Real.rpow_pos_of_pos (half_pos hr) _)
    (hN r hr hu) ht hτ,?_⟩
  have hl := (le_abs_self _).trans (HN t 0 (r • axis 0))
  rw [zero_sub,norm_neg,norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at hl
  exact hl

/-- The strict margin used by the compact pulse cannot hold for the literal
Gaussian series. Its free density has precisely the printed power. -/
theorem no_strict_gap (hS : Slow S) (hε : 0 < ε) (T : ℝ) :
    ∀ᶠ N in atTop, ¬ DensityGap T (series ε T S (exponent true) N) := by
  obtain ⟨C,_,h⟩ := gap_upper hS hε T
  filter_upwards [h] with N hN
  rintro ⟨r,τ,D,hp,_,_,_,_,_,hm,hd⟩
  have h₀ := hm.const_mul C
  rw [mul_zero] at h₀
  obtain ⟨k,hk,hu⟩ := (hd.and (h₀.eventually_lt_const zero_lt_one)).exists
  obtain ⟨hr,hτ,hD⟩ := hp k
  have hl := hk (T - τ k) (by rw [sub_sub_cancel]; exact ⟨half_le_self hτ.le,le_rfl⟩)
  have hb := hl.trans ((le_abs_self _).trans (hN _ _))
  rw [abs_of_pos hr] at hb
  change C * (r k ^ ((1:ℝ)/128) / D k) < 1 at hu
  rw [← mul_div_assoc, div_lt_iff₀ hD, one_mul] at hu
  exact hu.not_ge hb

end BoltzmannBlowup.Fluid.GaussianPulse
