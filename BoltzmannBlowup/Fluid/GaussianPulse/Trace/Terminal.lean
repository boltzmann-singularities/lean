module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Sum

/-!
# Extended velocity integrals at the Gaussian focus

In `eq:pulse`, every shell in velocity contributes its full power
at the focus. The nonnegative extended integral diverges there even
when this power vanishes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

/-- At the focus, every individual shell realizes its unattenuated power from below. -/
theorem terminal_floor (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ n ≥ N, c * sc n (growth d m) ≤ terms ε T S d m 0 n := by
  obtain ⟨c,hc,h⟩ := scaled_lower hN hε hm T
  refine ⟨c,hc,fun n hn => ?_⟩
  have h₀ (a : ℝ) : ratio a 0 n ∈ Icc (0:ℝ) 1 := by simp [ratio]
  simpa only [one_mul] using h hn (τ := 0) zero_le_one (fun _ hw => by
    rw [one_mul]
    exact center_short (h₀ _) (h₀ _) hw)

/-- Local finiteness in velocity implies pointwise summability with every weight. -/
theorem point_summable (hN : Tail.Controls S d N) (hε : 0 < ε)
    (T m t : ℝ) (v : Vel) :
    Summable (fun i => weighted m (shell ε T S d (N+i)) t v) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((velocity_top hε).eventually (eventually_gt_atTop (2*‖v‖)))
  refine summable_of_ne_finset_zero (s := Finset.range k) (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine mul_eq_zero_of_right _ (not_ne_iff.mp (fun h => ?_))
  linarith only [hk (N+i) (by omega),(shell_velocity_support hε (hN.valid i) h).1]

/-- Tonelli at all times, including infinite terminal integrals. -/
theorem extended (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T τ : ℝ) :
    (∫⁻ v, ENNReal.ofReal (weighted m (series ε T S d N) (T-τ) v)) =
      ∑' i, ENNReal.ofReal (terms ε T S d m τ (N+i)) := by
  let F (i : ℕ) := weighted m (shell ε T S d (N+i)) (T-τ)
  have hi (i : ℕ) : Integrable (F i) := term_integrable (hN.valid i) hε hm T d _
  have hp (i : ℕ) (v : Vel) : 0 ≤ F i v :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hN.nonneg hε (Nat.le_add_right N i) T _ _ _)
  have he (v : Vel) : ENNReal.ofReal (weighted m (series ε T S d N) (T-τ) v) =
      ∑' i, ENNReal.ofReal (F i v) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hp i v)
      (point_summable hN hε T m (T-τ) v)]
    simp only [F,weighted,series,tsum_mul_left]
  simp only [he]
  rw [lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)]
  exact tsum_congr (fun i => (ofReal_integral_eq_lintegral_ofReal
    (hi i) (.of_forall (hp i))).symm)

/-- Divergence at and above the first transition order, for real weights. -/
theorem infinite (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m)
    (hg : 0 ≤ growth d m) (T : ℝ) :
    (∫⁻ v, ENNReal.ofReal (weighted m (series ε T S d N) T v)) = ⊤ := by
  obtain ⟨c,hc,hl⟩ := terminal_floor hN hε hm T
  have he := extended hN hε hm T 0
  rw [sub_zero] at he
  rw [he]
  apply top_le_iff.mp
  refine (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
    (ENNReal.ofReal_ne_zero_iff.mpr hc)).ge.trans ?_
  refine tsum_le_tsum (fun i => ENNReal.ofReal_le_ofReal ?_)
  exact (le_mul_of_one_le_right hc.le (one_le_sc _ hg)).trans
    (hl _ (Nat.le_add_right N i))

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
