module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Sample

/-!
# Integration of the Gaussian shell comparisons

For Section 3, `eq:pulse`. Upper estimates use a fixed velocity
ball in normalized variables. The annular patch giving the lower
estimate also has a fixed positive volume.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

/-- Admissibility at and beyond the chosen tail index. -/
theorem admissible_at (hN : Tail.Controls S d N) (hn : N ≤ n) :
    (S.P n).K₀ ≤ speed n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hN.valid j

/-- No cancellation in the velocity integral. -/
theorem sample_nonneg (hN : Tail.Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T m τ : ℝ) (w : Vel) : 0 ≤ sample ε T S d m τ n w :=
  mul_nonneg (pow_nonneg (velocity_pos hε _).le _)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hN.nonneg hε hn T _ _ _))

private theorem scaled_le (hN : Tail.Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (hm : 0 ≤ m) (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ w, a * profileAt τ n w ≤ b) (w : Vel) :
    a * sample ε T S d m τ n w ≤ 2 * ε^m * 4^m * b * sc n (growth d m) := by
  refine (mul_le_mul_of_nonneg_left (sample_compare hN hε hn T m τ w).2 ha).trans ?_
  rw [mainTerm]
  have hs := sc_pos n (growth d m)
  by_cases hw : profileAt τ n w = 0
  · rw [hw,mul_zero,mul_zero,mul_zero]
    positivity
  calc
    _ = 2 * ε^m * ‖w‖^m * (a * profileAt τ n w) * sc n (growth d m) := by ring
    _ ≤ _ := by
      have hp : 0 ≤ profileAt τ n w := center_nonneg _ _ _
      gcongr
      · exact (center_range hw).2
      · exact h w

/-- Multiplying the kernel by a nonnegative scalar and bounding its
supremum gives a corresponding estimate for the physical shell moment. -/
theorem scaled_upper (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T : ℝ) :
    ∃ C > (0:ℝ), ∀ {n}, N ≤ n → ∀ {τ a b : ℝ}, 0 ≤ a → 0 ≤ b →
    (∀ w, a * profileAt τ n w ≤ b) →
      a * terms ε T S d m τ n ≤ C * b * sc n (growth d m) := by
  let R := Metric.closedBall (0:Vel) 4
  let C := volume.real R * (2 * ε^m * 4^m)
  refine ⟨C + 1,by unfold C;positivity,?_⟩
  intro n hn τ a b ha hb h
  have hz : ∀ w ∉ R, a * sample ε T S d m τ n w = 0 := by
    intro w hw
    have hp : profileAt τ n w = 0 := by
      contrapose! hw
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact (center_range hw).2)
    have hu := (sample_compare hN hε hn T m τ w).2
    rw [mainTerm,hp,mul_zero,mul_zero] at hu
    exact mul_eq_zero_of_right _ (le_antisymm hu (sample_nonneg hN hε hn T m τ w))
  have hi := (sample_integrable (admissible_at hN hn) hε hm T d τ).const_mul a
  have hf : volume R ≠ ⊤ := measure_closedBall_lt_top.ne
  let B := 2 * ε^m * 4^m * b * sc n (growth d m)
  rw [← integral_sample hε,← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (integral_mono hi.integrableOn (integrableOn_const (C := B) hf)
    (scaled_le hN hε hn hm T ha hb h)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  calc
    _ = C * b * sc n (growth d m) := by unfold B C;ring
    _ ≤ _ := by
      have hs := sc_nonneg n (growth d m)
      gcongr
      exact le_add_of_nonneg_right zero_le_one

/-- A lower bound on the transverse patch gives a lower bound for the
physical shell moment with the same constant in every time window. -/
theorem scaled_lower (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ {n}, N ≤ n → ∀ {τ a : ℝ}, 0 ≤ a →
    (∀ w ∈ transverseSet, patchConstant ≤ a * profileAt τ n w) →
      c * sc n (growth d m) ≤ a * terms ε T S d m τ n := by
  obtain ⟨c,hc,h⟩ := transverse_mass
  have hp := patchConstant_pos
  refine ⟨c * (ε^m * patchConstant / 2),by positivity,?_⟩
  intro n hn τ a ha hl
  rw [← integral_sample hε,← integral_const_mul,mul_assoc c]
  refine h ((sample_integrable (admissible_at hN hn) hε hm T d τ).const_mul a)
    (fun w => mul_nonneg ha (sample_nonneg hN hε hn T m τ w)) (fun w hw => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_compare hN hε hn T m τ w).1 ha)
  have hs := sc_pos n (growth d m)
  calc
    _ ≤ ε^m * (a * profileAt τ n w) / 2 * sc n (growth d m) :=
      mul_le_mul_of_nonneg_right (by gcongr; exact hl w hw) hs.le
    _ ≤ ε^m * (a * profileAt τ n w) / 2 * sc n (growth d m) * ‖w‖^m :=
      le_mul_of_one_le_right
        (mul_nonneg (half_pos (mul_pos (by positivity) (hp.trans_le (hl w hw)))).le hs.le)
        (Real.one_le_rpow hw.1 hm)
    _ = _ := by rw [mainTerm]; ring

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
