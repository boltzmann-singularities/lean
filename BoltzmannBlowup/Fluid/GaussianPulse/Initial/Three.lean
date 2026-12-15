module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Sums

/-!
# Uniform bounds through the third derivative

In the proof of (3.6), `eq:data`, the strict inequality
$d+3\kappa>0$ at the printed exponent $\kappa=1/64$ permits a
geometric remainder even for the third derivative. We keep a single
rate for the series and all its segments on the full time interval.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse InitialEstimates

variable {ε T d : ℝ} {S : Packets} {N : ℕ}

namespace InitialEstimates

/-- Global phase derivative bound at all orders up to three. -/
theorem three_rate (S : Packets) (hε : 0 < ε) (T : ℝ) (m : ℕ) (hm : m ≤ 3) :
    ∃ C > (0:ℝ), ∀ d ∈ Icc (-(1:ℝ)/256) (1/128), ∀ N, Data.Valid S N →
      ∀ t ∈ Icc 0 T, ∀ p : Phase,
        ‖iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N t)) p‖ ≤ C * tail N ∧
        ∀ J, ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J t)) p‖ ≤
          C * tail N := by
  obtain ⟨C,hC,hc⟩ := basic_bound S hε T m
  refine ⟨C,hC,fun d hd N hn t ht p => ?_⟩
  have h₁ : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have h₂ : (m:ℝ)-d-3*(1+speedPower) ≤ -γ := by
    unfold γ speedPower
    linarith only [h₁,hd.1]
  have hh (k : ℕ) :
      ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d (N+k) t)) p‖ ≤
        C * rate (N+k) * 1 := by
    refine (hc d hd.2 _ (hn k) t ht p.1 p.2).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sc_le _ h₂) hC.le)
      (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖Y ε T t p.1 p.2‖]))
      (Real.exp_pos _).le (mul_nonneg hC.le (rate_pos _).le)
  simpa only [mul_one] using sum_unweighted hε hn m p hC.le zero_le_one hh

/-- The velocity scaling makes the global bound uniform in all the
density exponents of the construction. -/
theorem three_small (S : Packets) (hε : 0 < ε) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ d ∈ Icc (-(1:ℝ)/256) (1/128), ∀ j : ℕ, j ≤ 3 →
      ∀ t ∈ Icc 0 T,
        (∀ p : Phase, ‖iteratedFDeriv ℝ j (Function.uncurry (series ε T S d N t)) p‖ ≤ δ) ∧
        ∀ J, ∀ p : Phase,
          ‖iteratedFDeriv ℝ j (Function.uncurry (segment ε T S d N J t)) p‖ ≤ δ := by
  have h (j : ℕ) (hj : j ∈ Iic 3) :
      ∀ᶠ N in atTop, ∀ d ∈ Icc (-(1:ℝ)/256) (1/128), ∀ t ∈ Icc 0 T,
        (∀ p : Phase, ‖iteratedFDeriv ℝ j (Function.uncurry (series ε T S d N t)) p‖ ≤ δ) ∧
        ∀ J, ∀ p : Phase,
          ‖iteratedFDeriv ℝ j (Function.uncurry (segment ε T S d N J t)) p‖ ≤ δ := by
    obtain ⟨C,_,hc⟩ := three_rate S hε T j hj
    filter_upwards [Data.eventually_valid S,tail_small C hδ] with N hn hs d hd t ht
    exact ⟨fun p => (hc d hd N hn t ht p).1.trans hs,
      fun J p => ((hc d hd N hn t ht p).2 J).trans hs⟩
  filter_upwards [(eventually_all_finite (finite_Iic 3)).mpr h] with N hn
  exact fun d hd j hj => hn j hj d hd

end InitialEstimates

/-- Uniform smallness in the phase norm through order three on either
branch and for all upper cutoffs including the infinite series. -/
theorem eventually_cb3 (_hS : Slow S) (hε : 0 < ε) (_hT : 0 < T) (b : Bool)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ j : ℕ, j ≤ 3 → ∀ t ∈ Icc 0 T,
      (∀ p : Phase, ‖iteratedFDeriv ℝ j
        (Function.uncurry (series ε T S (exponent b) N t)) p‖ ≤ δ) ∧
      ∀ J, ∀ p : Phase, ‖iteratedFDeriv ℝ j
        (Function.uncurry (segment ε T S (exponent b) N J t)) p‖ ≤ δ :=
  (three_small S hε T hδ).mono fun _ hn =>
    hn (exponent b) ⟨exponent_lower b,exponent_upper b⟩

end BoltzmannBlowup.Fluid.GaussianPulse
