module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Sums

/-!
# Rapid decay of every phase derivative of a finite Gaussian segment

§5.2, `sec:perturbation` and `eq:datum`. On any fixed finite segment, the velocity is bounded where the
shell contributes. The Gaussian in the transported position therefore gives
a Gaussian bound in the full phase norm, uniformly up to the focus. Only
the multiplicative constants depend on the upper cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse InitialEstimates

variable {S : Packets} {ε T d t : ℝ} {N : ℕ}

/-- Simultaneous position and velocity bound on the support of a shell. -/
private theorem phase_norm (hε : 0 < ε) (ht : t ∈ Icc 0 T) {p : Phase} {R : ℝ}
    (hv : ‖p.2‖ ≤ R) :
    ‖p‖ ≤ ‖Y ε T t p.1 p.2‖ + (1+T/ε)*R := by
  have hT := ht.1.trans ht.2
  have hr := (norm_nonneg _).trans hv
  have hτ := div_nonneg (sub_nonneg.mpr ht.2) hε.le
  have hm : (T-t)/ε * ‖p.2‖ ≤ T/ε * R :=
    mul_le_mul (div_le_div_of_nonneg_right (sub_le_self _ ht.1) hε.le) hv
      (norm_nonneg _) (div_nonneg hT hε.le)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have hx : ‖p.1‖ ≤ ‖Y ε T t p.1 p.2‖ + (T-t)/ε * ‖p.2‖ := by
      simpa only [Y,freeX,add_sub_cancel_right,norm_smul_of_nonneg hτ] using
        norm_sub_le (p.1 + ((T-t)/ε) • p.2) (((T-t)/ε) • p.2)
    linarith only [hx,hm,hr]
  exact hv.trans (le_add_of_nonneg_of_le (norm_nonneg _)
    (le_mul_of_one_le_left hr (le_add_of_nonneg_right (div_nonneg hT hε.le))))

private theorem phase_exp (hε : 0 < ε) (ht : t ∈ Icc 0 T) {p : Phase} {R : ℝ}
    (hv : ‖p.2‖ ≤ R) :
    Real.exp ((1:ℝ)/4 * ‖p‖^2) * Real.exp (-‖Y ε T t p.1 p.2‖^2/2) ≤
      Real.exp (((1+T/ε)*R)^2/2) := by
  have h := pow_le_pow_left₀ (norm_nonneg p) (phase_norm hε ht hv) 2
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith only [h,sq_nonneg (‖Y ε T t p.1 p.2‖ - (1+T/ε)*R)]

/-- For each finite upper truncation, a fixed Gaussian weight in the full
phase norm controls every derivative of the transported segment. -/
theorem segment_phase_gaussian (hε : 0 < ε) (hd : d ≤ 1/128) (hv : Data.Valid S N)
    (j m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      Real.exp ((1:ℝ)/4 * ‖z‖^2) *
        ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N j t)) z‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := basic_bound S hε T m
  let a := (m:ℝ)-d-3*(1+speedPower)
  let b (n : ℕ) := A * sc n a * Real.exp (((1+T/ε)*(4*velocity ε n))^2/2)
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg (mul_nonneg hA.le (sc_nonneg _ _)) (Real.exp_pos _).le
  refine ⟨∑ i ∈ Finset.range j, b (N+i),Finset.sum_nonneg fun _ _ => hb _,fun t ht z => ?_⟩
  refine (mul_le_mul_of_nonneg_left (segment_sum hv ε T d m j t z) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hz : iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d (N+i) t)) z = 0
  · rw [hz,norm_zero,mul_zero]
    exact hb _
  have hr := (shell_jet_support (x := z.1) (v := z.2) hε (hv i) hz).2
  refine (mul_le_mul_of_nonneg_left (ha d hd _ (hv i) t ht z.1 z.2) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (phase_exp hε ht hr) (mul_nonneg hA.le (sc_nonneg _ _))

/-- Joint rapid decay of all phase derivatives, uniform on the time slab
for a fixed number of shells. -/
theorem segment_phase_decay_slab (hε : 0 < ε) (hd : d ≤ 1/128) (hv : Data.Valid S N)
    (j m k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N j t)) z‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := segment_phase_gaussian (T := T) hε hd hv j m
  obtain ⟨B,hB,hb⟩ := BoltzmannBlowup.Regular.poly_exp k (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨B*A,mul_nonneg hB.le hA,fun t ht z => ?_⟩
  refine (mul_le_mul_of_nonneg_right (hb ‖z‖ (norm_nonneg _)) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha t ht z) hB.le

/-- The all-phase rapid decay hypothesis used for the exact truncated
initial data in the perturbation argument. -/
theorem segment_phase_decay (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) (hv : Data.Valid S N)
    (j m k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N j 0)) z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := segment_phase_decay_slab (T := T) hε hd hv j m k
  exact ⟨C,hC,h 0 ⟨le_rfl,hT.le⟩⟩

end BoltzmannBlowup.Fluid.GaussianPulse
