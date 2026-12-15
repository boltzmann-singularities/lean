module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Moment

/-!
# Summation of the sharp geometric rates

For the two bounds in `eq:data` the factors left after the
pointwise comparison and after integration have different geometric
exponents. Keep both rates, including the dimensional version of
the phase contribution from each shell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

/-- Common derivative profile on a fixed time set. The amplitude
exponent a equals j−d for jets of order j. -/
def Profile (ε T a : ℝ) (I : Set ℝ) (F : ℕ → Gas) : Prop :=
  ∃ A > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ I, ShellBound ε T t n (A*sc n a) (F n t)

/-- Exponent of each term relative to the narrow weight of order m. -/
def relative (a m : ℝ) := a + (1+speedPower)*(m-3)

/-- Geometric exponent for the phase moment of order m. -/
def weighted (a m : ℝ) := a + (-3+β+(1+speedPower)*m)

variable {a m : ℝ} {I : Set ℝ} {F : ℕ → Gas}

/-- The shell-by-shell pointwise bound, with its exact rate. -/
theorem Profile.narrow_rate (h : Profile ε T a I F) (hε : 0 < ε) (hm : 0 ≤ m) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ I, ∀ x v,
      |F n t x v| ≤ C * sc n (relative a m) * narrow ε T m t x v := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A*comparison ε m,mul_pos hA (comparison_pos hε m),?_⟩
  filter_upwards [ha,eventually_width hε] with n hn hw t ht x v
  refine ((hn t ht).pointwise hε hm hw x v).trans_eq ?_
  rw [relative,← sc_mul]
  ring

/-- The integral bound keeps the factor r³ B from the spatial integral
and (K/r)^m from weighting in velocity. -/
theorem Profile.moment_rate (h : Profile ε T a I F) (hε : 0 < ε) (hm : 0 ≤ m) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ I,
      Integrable (phaseWeight m (F n t)) (volume.prod volume) ∧
        phaseNorm m (F n t) ≤ C * sc n (weighted a m) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨C,hC,hc⟩ := moment hε hm
  refine ⟨A*C,mul_pos hA hC,?_⟩
  filter_upwards [ha] with n hn t ht
  obtain ⟨hi,hu⟩ := hc (hn t ht)
  refine ⟨hi,hu.trans_eq ?_⟩
  rw [weighted,← sc_mul n a]
  ring

/-- Rewriting the geometric exponent with the original dimensional scales. -/
theorem weighted_eq (n : ℕ) (a m : ℝ) :
    sc n (weighted a m) = radius n ^ (3-a) * axialScale n * (speed n / radius n) ^ m := by
  rw [weighted,radius,axialScale,speed,sc_div,sc_rpow,sc_rpow,sc_mul,sc_mul]
  congr 1
  ring

private theorem small_sum (ha : a < 0) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ J, (∑ k ∈ Finset.range J, C * sc (N+k) a) ≤ δ := by
  let r (n : ℕ) := sc n a
  have hs : Summable r := summable_sc ha
  have ht := (tendsto_sum_nat_add r).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hδ)] with N hN J
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hN
  simpa only [Nat.add_comm N] using
    ((summable_nat_add_iff N).mpr hs).sum_le_tsum (Finset.range J)
      (fun k _ => sc_nonneg _ _)

/-- Summed pointwise estimates for the absolute values. The cutoff
works simultaneously for all later starting indices and all lengths. -/
theorem Profile.narrow_sum (h : Profile ε T a I F) (hε : 0 < ε) (hm : 0 ≤ m)
    (ha : relative a m < 0) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ J, ∀ t ∈ I, ∀ x v,
      (∑ k ∈ Finset.range J, |F (N+k) t x v|) ≤ δ * narrow ε T m t x v := by
  obtain ⟨C,hC,hc⟩ := h.narrow_rate hε hm
  obtain ⟨k,hk⟩ := eventually_atTop.mp hc
  filter_upwards [small_sum ha hC hδ,eventually_ge_atTop k] with N hN hNk J t ht x v
  refine (Finset.sum_le_sum (s := Finset.range J)
    (fun i _ => hk (N+i) (by omega) t ht x v)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hN J) (Gain.narrow_pos ..).le

/-- Weighted estimates for a continuous function dominated by the
finite sum. This covers the Euclidean phase gradient as well. -/
theorem Profile.moment_sum (h : Profile ε T a I F) (hε : 0 < ε) (hm : 0 ≤ m)
    (ha : weighted a m < 0) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ J, ∀ t ∈ I, ∀ g : Vel → Vel → ℝ,
      Continuous (Function.uncurry g) →
      (∀ x v, |g x v| ≤ ∑ k ∈ Finset.range J, |F (N+k) t x v|) →
      Integrable (phaseWeight m g) (volume.prod volume) ∧ phaseNorm m g ≤ δ := by
  obtain ⟨C,hC,hc⟩ := h.moment_rate hε hm
  obtain ⟨k,hk⟩ := eventually_atTop.mp hc
  filter_upwards [small_sum ha hC hδ,eventually_ge_atTop k] with N hN hNk J t ht g hg he
  let f i := phaseWeight m (F (N+i) t)
  have hi (i : ℕ) (_ : i ∈ Finset.range J) : Integrable (f i) (volume.prod volume) :=
    (hk (N+i) (by omega) t ht).1
  have hsum := integrable_finsetSum _ hi
  have hle (p : Phase) : phaseWeight m g p ≤ ∑ i ∈ Finset.range J, f i p := by
    simp only [f,phaseWeight,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (he p.1 p.2) (Real.rpow_nonneg (bracket_pos _).le _)
  have hgi := hsum.mono' (phase_continuous hg m).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (phase_nonneg ..)]; exact hle p)
  refine ⟨hgi,(integral_mono hgi hsum hle).trans ?_⟩
  rw [integral_finsetSum _ hi]
  exact (Finset.sum_le_sum (fun i _ => (hk (N+i) (by omega) t ht).2)).trans (hN J)

end Data

end BoltzmannBlowup.Fluid.GaussianPulse
