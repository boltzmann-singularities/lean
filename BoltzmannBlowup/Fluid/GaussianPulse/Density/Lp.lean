module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Sum
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The critical local norm for recentered density derivatives

In `sec:conclude` each derivative on a ball has a summable
majorant independent of time. For a fixed shell the same local norm goes
to zero, so dominated convergence in the shell index yields the limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {d T t R C : ℝ} {N n : ℕ} {H : Gas}

/-- Local $L^3$ norm of one rescaled derivative. -/
def cost (S : Packets) (d T : ℝ) (i : Fin 3) (R t : ℝ) (n : ℕ) : ℝ :=
  (eLpNorm (slope S d T i t n) 3 (inside R)).toReal

/-- The two pieces of spatial control needed for each shell. -/
structure Estimate (S : Packets) (d C : ℝ) (n : ℕ) : Prop where
  /-- The coefficient is positive. -/
  positive : 0 < C
  /-- The packet is smooth at this index. -/
  smooth : ∀ T t : ℝ, ContDiff ℝ ∞ (term S d T t n)
  /-- Sharp transverse decay after rescaling in space. -/
  rate : ∀ {T t : ℝ}, t < T → ∀ i x, ‖slope S d T i t n x‖ ≤
    C * sc n (-d) * densityScale T t n * bracket (densityScale T t n • x) ^ (-2:ℝ)

/-- Uniform estimates on every sufficiently late shell. -/
theorem SpatialBounds.estimate (h : SpatialBounds S d) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ n ≥ N, Estimate S d C n := by
  obtain ⟨C,hC,hb⟩ := h.slope_rate
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((admissible S).and hb)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN n hn
  obtain ⟨ha,hu⟩ := hM n (hN.trans hn)
  exact ⟨hC,term_smooth ha d,hu⟩

/-- The critical global $L^3$ bound is independent of the dilation. -/
theorem Estimate.global (h : Estimate S d C n) (ht : t < T) (i : Fin 3) :
    MemLp (slope S d T i t n) 3 volume ∧
    (eLpNorm (slope S d T i t n) 3 volume).toReal ≤ C * sc n (-d) *
      (eLpNorm (fun y : Vel => bracket y ^ (-2:ℝ)) 3 volume).toReal :=
  critical_norm (mul_nonneg h.positive.le (sc_nonneg _ _)) (densityScale_pos ht n)
    (slope_continuous (h.smooth T t) i) (h.rate ht i)

/-- Restriction to any ball preserves the uniform critical estimate. -/
theorem Estimate.local_bound (h : Estimate S d C n) (ht : t < T) (i : Fin 3) (R : ℝ) :
    MemLp (slope S d T i t n) 3 (inside R) ∧
    cost S d T i R t n ≤ C * sc n (-d) *
      (eLpNorm (fun y : Vel => bracket y ^ (-2:ℝ)) 3 volume).toReal := by
  obtain ⟨hm,hu⟩ := h.global ht i
  exact ⟨hm.restrict _,(ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hu⟩

/-- On a fixed ball the small prefactor of the recentered derivative
forces the local norm of each fixed shell to vanish. -/
theorem Estimate.vanishes (h : Estimate S d C n) (T : ℝ) (i : Fin 3) (R : ℝ) :
    Tendsto (fun t => cost S d T i R t n) (𝓝[<] T) (𝓝 0) := by
  have hm : MemLp (fun _ : Vel => (1:ℝ)) 3 (inside R) := by
    have : IsFiniteMeasure (inside R) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact memLp_const _
  let K := (eLpNorm (fun _ : Vel => (1:ℝ)) 3 (inside R)).toReal
  have hz := ((densityScale_zero T n).const_mul (C * sc n (-d))).mul_const K
  rw [mul_zero,zero_mul] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < T at ht
  have ha := mul_nonneg (mul_nonneg h.positive.le (sc_nonneg n (-d))) (densityScale_pos ht n).le
  refine (lp_comparison ha (slope_continuous (h.smooth T t) i) hm ?_).2
  intro x
  refine (h.rate ht i x).trans (mul_le_mul_of_nonneg_left ?_ ha)
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
    (one_le_bracket (densityScale T t n • x)) (by norm_num : (-2:ℝ) ≤ 0)

/-- Minkowski's estimate for the pointwise convergent series, using Fatou
to pass from finite sums to the limit. -/
theorem series_bound {E : Type} [NormedAddCommGroup E]
    {μ : Measure Vel} {g : Vel → E} {f : ℕ → Vel → E}
    (hg : Continuous g) (hf : ∀ j, MemLp (f j) 3 μ)
    (hs : ∀ x, HasSum (fun j => f j x) (g x))
    (hb : Summable (fun j => (eLpNorm (f j) 3 μ).toReal)) :
    MemLp g 3 μ ∧ (eLpNorm g 3 μ).toReal ≤ ∑' j, (eLpNorm (f j) 3 μ).toReal := by
  refine lp_closed (f := fun J => fun x => ∑ j ∈ Finset.range J, f j x)
    (fun J => memLp_finsetSum _ (fun j _ => hf j)) hg.aestronglyMeasurable
    (fun x => (hs x).tendsto_sum_nat) (Eventually.of_forall (fun J => ?_))
  refine le_trans ?_ (hb.sum_le_tsum (Finset.range J) (fun _ _ => ENNReal.toReal_nonneg))
  have hfin (j : ℕ) (_ : j ∈ Finset.range J) := (hf j).eLpNorm_ne_top
  rw [← ENNReal.toReal_sum hfin]
  rw [show (fun x => ∑ j ∈ Finset.range J, f j x) = ∑ j ∈ Finset.range J, f j from
    funext fun x => (Finset.sum_apply x _ _).symm]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) (eLpNorm_sum_le (by norm_num))

private theorem majorant (hd : 0 < d) (N : ℕ) (C : ℝ) :
    Summable (fun j => C * sc (N+j) (-d) *
      (eLpNorm (fun y : Vel => bracket y ^ (-2:ℝ)) 3 volume).toReal) := by
  have hs := summable_sc (neg_lt_zero.mpr hd)
  simpa only [Nat.add_comm _ N] using
    (((summable_nat_add_iff N).2 hs).mul_left C).mul_right
      (eLpNorm (fun y : Vel => bracket y ^ (-2:ℝ)) 3 volume).toReal

/-- Summation of the local derivative estimates at a positive density exponent. -/
theorem Represents.limit (h : Represents S d T N H) (hd : 0 < d)
    (hc : ∀ n ≥ N, Estimate S d C n) (i : Fin 3) (R : ℝ) :
    (∀ t < T, MemLp (rescaledDensityDerivative T H i t) 3 (inside R)) ∧
    Tendsto (fun t => (eLpNorm (rescaledDensityDerivative T H i t) 3 (inside R)).toReal)
      (𝓝[<] T) (𝓝 0) := by
  let b := fun j => C * sc (N+j) (-d) *
    (eLpNorm (fun y : Vel => bracket y ^ (-2:ℝ)) 3 volume).toReal
  let f := fun t j => cost S d T i R t (N+j)
  have hb : Summable b := majorant hd N C
  have hu (t : ℝ) (ht : t < T) (j : ℕ) : ‖f t j‖ ≤ b j := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t j from ENNReal.toReal_nonneg)]
    exact ((hc _ (Nat.le_add_right N j)).local_bound ht i R).2
  have hk (t : ℝ) (ht : t < T) : MemLp (rescaledDensityDerivative T H i t) 3 (inside R) ∧
      (eLpNorm (rescaledDensityDerivative T H i t) 3 (inside R)).toReal ≤ ∑' j, f t j :=
    series_bound (f := fun j => slope S d T i t (N+j))
      (density_derivative_continuous (h.smooth ht) T i)
      (fun j => ((hc _ (Nat.le_add_right N j)).local_bound ht i R).1)
      (h.gradient ht i) (Summable.of_norm_bounded hb (hu t ht))
  refine ⟨fun t ht => (hk t ht).1,?_⟩
  have hv := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0:ℝ)) hb
    (fun j => (hc _ (Nat.le_add_right N j)).vanishes T i R)
    (show ∀ᶠ t in 𝓝[<] T, ∀ j, ‖f t j‖ ≤ b j from
      by filter_upwards [self_mem_nhdsWithin] with t ht; exact hu t ht)
  rw [tsum_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hk t ht).2

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
