module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Sums

/-!
# Rapid velocity bounds of the initial Gaussian superposition

For `eq:datum` (5.1), the finite segments have global velocity support
and the spatial Gaussian gives a uniform velocity bound of every order
on bounded position sets. In `local_rate` we retain the same constants
for every segment and for the infinite series at each pre-focus time.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates

open Pulse

variable {ε T d t : ℝ} {S : Packets} {N : ℕ}

/-- Each segment has rapid velocity decay of every phase derivative.
The constants can depend on the upper cutoff. -/
theorem segment_rapid (hε : 0 < ε) (hd : d ≤ 1/128) (hn : Data.Valid S N)
    (J : ℕ) (ht : t ∈ Icc 0 T) :
    Classical.Rapid (Function.uncurry (segment ε T S d N J t)) := by
  refine ⟨hn.segment_smooth ε T d J t,fun m k => ?_⟩
  obtain ⟨C,hC,hc⟩ := basic_bound S hε T m
  let a := (m:ℝ)-d-3*(1+speedPower)
  let b (n : ℕ) := (1+4*velocity ε n)^k * (C*sc n a)
  have hb (n : ℕ) : 0 ≤ b n := by
    have hv := velocity_pos hε n
    have hr := sc_pos n a
    unfold b
    positivity
  refine ⟨∑ j ∈ Finset.range J, b (N+j),
    Finset.sum_nonneg fun _ _ => hb _,fun p => ?_⟩
  have hw := pow_nonneg (bracket_pos p.2).le k
  refine (mul_le_mul_of_nonneg_left (segment_sum hn ε T d m J t p) hw).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hz : iteratedFDeriv ℝ m
      (Function.uncurry (shell ε T S d (N+j) t)) p = 0
  · rw [hz,norm_zero,mul_zero]
    exact hb _
  have hv := (shell_jet_support (x := p.1) (v := p.2) hε (hn j) hz).2
  have hx : bracket p.2 ≤ 1+4*velocity ε (N+j) :=
    (bracket_le _).trans (add_le_add le_rfl hv)
  refine (mul_le_mul_of_nonneg_left (hc d hd _ (hn j) t ht p.1 p.2) hw).trans ?_
  have hr := sc_pos (N+j) a
  have hex : Real.exp (-‖Y ε T t p.1 p.2‖^2/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg ‖Y ε T t p.1 p.2‖])
  exact mul_le_mul (pow_le_pow_left₀ (bracket_pos _).le hx _)
    (mul_le_of_le_one_right (mul_nonneg hC.le hr.le) hex)
    (mul_nonneg (mul_nonneg hC.le hr.le) (Real.exp_pos _).le)
    (pow_nonneg ((bracket_pos _).le.trans hx) _)

/-- At a time before the focus the lower velocity radius permits
absorption of every fixed derivative cost into the Gaussian. -/
theorem local_rate (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128) (ht : t ∈ Ico 0 T)
    (m k : ℕ) (R : ℝ) :
    ∃ C > (0:ℝ), ∀ N, Data.Valid S N → ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N t)) (x,v)‖ ≤
        C * tail N ∧
      ∀ J, bracket v ^ k * ‖iteratedFDeriv ℝ m
        (Function.uncurry (segment ε T S d N J t)) (x,v)‖ ≤ C * tail N := by
  let a := (m:ℝ)-d-3*(1+speedPower)
  obtain ⟨D,hD,hb⟩ := geometric_bound hε ht.2 (by norm_num : (0:ℝ)<1/2) a R k
  obtain ⟨C,hC,hc⟩ := basic_bound S hε T m
  refine ⟨C*D,mul_pos hC hD,fun N hn x v hx => ?_⟩
  have hp := bracket_pos v
  have h (j : ℕ) : bracket v ^ k * ‖iteratedFDeriv ℝ m
      (Function.uncurry (shell ε T S d (N+j) t)) (x,v)‖ ≤ C * D * rate (N+j) * 1 := by
    by_cases hz : iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d (N+j) t)) (x,v) = 0
    · rw [hz,norm_zero,mul_zero]
      have hr := rate_pos (N+j)
      positivity
    have hv := (shell_jet_support hε (hn j) hz).1
    have hu := hb (N+j) x v hx hv
    rw [show -(1/2:ℝ) * ‖Y ε T t x v‖^2 = -‖Y ε T t x v‖^2/2 by ring,
      Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < bracket v ^ k)] at hu
    have hs : radius (N+j) ≤ rate (N+j) := sc_le _ (by norm_num [γ])
    refine (mul_le_mul_of_nonneg_left (hc d hd _ (hn j) t ⟨ht.1,ht.2.le⟩ x v)
      (by positivity : 0 ≤ bracket v ^ k)).trans ?_
    rw [mul_one,mul_assoc C,mul_left_comm,mul_comm (bracket v ^ k),mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hs hD.le)) hC.le
  simpa only [mul_one] using sum_bound hε hn m (x,v) (pow_nonneg hp.le k)
    (mul_pos hC hD).le zero_le_one h

/-- Rapid velocity decay of all derivatives on each bounded position
set in the initial slice of the untruncated Gaussian population. -/
theorem initial_rapid (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) (hn : Data.Valid S N)
    (m k : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N 0)) (x,v)‖ ≤ C := by
  obtain ⟨C,_,hc⟩ := local_rate S hε hd (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT⟩) m k R
  exact ⟨C*tail N,fun x v hx => (hc N hn x v hx).1⟩

end BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates
