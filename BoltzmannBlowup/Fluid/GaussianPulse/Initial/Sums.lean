module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Uniform
public import BoltzmannBlowup.Fluid.Pulse.Tail

/-!
# Local and uniform summation of the phase derivatives

For `eq:pulse` (3.4) and `eq:datum` (5.1), a fixed phase point has
a neighbourhood on which the infinite sum is finite. Thus a uniform
weighted estimate of every segment passes to the full series, with
the same constant. This is used in `sum_bound`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates

open Pulse

variable {ε T d t : ℝ} {S : Packets} {N : ℕ}

/-- The norm of each derivative is bounded by the sum of the shell norms. -/
theorem segment_sum (hn : Data.Valid S N) (ε T d : ℝ) (m J : ℕ) (t : ℝ) (p : Phase) :
    ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J t)) p‖ ≤
      ∑ k ∈ Finset.range J,
        ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d (N+k) t)) p‖ := by
  let f (k : ℕ) := Function.uncurry (shell ε T S d (N+k) t)
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) := shell_smooth (hn k) ε T d t
  have he : Function.uncurry (segment ε T S d N J t) =
      fun q => ∑ k ∈ Finset.range J, f k q := funext fun _ => Data.segment_apply ..
  rw [he,iteratedFDeriv_sum (fun k _ => (hf k).of_le (by simp)),Finset.sum_apply]
  exact norm_sum_le _ _

/-- At any phase point the derivatives of sufficiently long segments
and of the series agree exactly. -/
theorem eventually_segment_jet (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ)
    (N m : ℕ) (t : ℝ) (p : Phase) :
    ∀ᶠ J in atTop, iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J t)) p =
      iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N t)) p := by
  filter_upwards [Data.eventually_segment_phase hε T S d N t p] with J hJ
  exact (hJ.iteratedFDeriv ℝ m).eq_of_nhds

/-- Uniform estimates of the series and every segment with a common
pointwise weight on either side. -/
theorem sum_bound (hε : 0 < ε) (hn : Data.Valid S N) (m : ℕ) (p : Phase)
    {A C w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (h : ∀ k, A * ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d (N+k) t)) p‖ ≤
      C * rate (N+k) * w) :
    A * ‖iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N t)) p‖ ≤ C * tail N * w ∧
      ∀ J, A * ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J t)) p‖ ≤
        C * tail N * w := by
  have hs (J : ℕ) : A * ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J t)) p‖ ≤
      C * tail N * w := by
    refine (mul_le_mul_of_nonneg_left (segment_sum hn ε T d m J t p) hA).trans ?_
    rw [Finset.mul_sum]
    exact partial_bound hC hw N J h
  obtain ⟨J,hJ⟩ := (eventually_segment_jet hε T S d N m t p).exists
  exact ⟨by rw [← hJ]; exact hs J,hs⟩

/-- An unweighted version for uniform norms. -/
theorem sum_unweighted (hε : 0 < ε) (hn : Data.Valid S N) (m : ℕ) (p : Phase)
    {C w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    (h : ∀ k, ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d (N+k) t)) p‖ ≤
      C * rate (N+k) * w) :
    ‖iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N t)) p‖ ≤ C * tail N * w ∧
      ∀ J, ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J t)) p‖ ≤
        C * tail N * w := by
  simpa only [one_mul] using sum_bound (T := T) (d := d) (t := t) hε hn m p
    zero_le_one hC hw (fun k => by rw [one_mul]; exact h k)

/-- A uniform upper bound for the two inverse bracket factors. -/
theorem profile12_le_one (n : ℕ) (y z : Vel) : profile12 n y z ≤ 1 := by
  have h (a : ℝ) : ((1+a^2)^6)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  unfold profile12
  exact (mul_le_of_le_one_right (by positivity) (h _)).trans (h _)

/-- Dropping both angular weights leaves a bound summable for the
first three derivatives. -/
theorem basic_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d ≤ (1:ℝ)/128, ∀ n, (S.P n).K₀ ≤ speed n →
      ∀ t ∈ Icc 0 T, ∀ x v,
      ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d n t)) (x,v)‖ ≤
        C * sc n ((m:ℝ)-d-3*(1+speedPower)) * Real.exp (-‖Y ε T t x v‖^2/2) := by
  obtain ⟨C,hC,hc⟩ := uniform_shell S hε T m
  refine ⟨C,hC,fun d hd n ha t ht x v => ?_⟩
  have hp := sc_pos n ((m:ℝ)-d-3*(1+speedPower))
  exact (hc d hd n ha t ht x v).trans
    (mul_le_of_le_one_right (by positivity) (profile12_le_one _ _ _))

end BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates
