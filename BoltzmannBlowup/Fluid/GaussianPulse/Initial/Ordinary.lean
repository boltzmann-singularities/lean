module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Sums

/-!
# The ordinary phase estimate for incoming Gaussian data

For §5.2, `sec:perturbation`, ordinary derivatives are allowed one
power of the initial position per differentiation. At time zero
the velocity support gives $r^{-1}\le C_T\langle x\rangle(1+|Y|)$.
The polynomial factor in $Y$ is absorbed by the remaining Gaussian
in the estimate following `eq:data` (3.6). The lemma `ordinary_rate`
then controls both finite and infinite sums.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates

open Pulse

variable {ε T d : ℝ} {S : Packets} {n N : ℕ} {x v : Vel}

/-- The initial spatial cost of differentiating a shell. -/
theorem inverse_radius (hε : 0 < ε) (hT : 0 < T) (x : Vel)
    (h : velocity ε n / 2 ≤ ‖v‖) :
    sc n 1 ≤ 2/T * bracket x * (1+‖Y ε T 0 x v‖) := by
  have hh : T / ε * ‖v‖ ≤ ‖Y ε T 0 x v‖ + ‖x‖ := by
    simpa only [Y,freeX,sub_zero,add_sub_cancel_left,norm_smul_of_nonneg
      (div_pos hT hε).le] using norm_sub_le (x + (T/ε) • v) x
  have hv : T * sc n 1 / 2 ≤ T / ε * ‖v‖ := by
    have hs : ε * sc n 1 / 2 ≤ ‖v‖ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sc_le n (by norm_num [speedPower] : 1 ≤ 1+speedPower)) hε.le)
        (by norm_num : (0:ℝ) ≤ 2)).trans h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (div_pos hT hε).le)
    exact le_of_eq (by field_simp)
  have hu : ‖Y ε T 0 x v‖ ≤ bracket x * ‖Y ε T 0 x v‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket _)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hT]
  linarith only [hv,hh,hu,norm_le_bracket x]

/-- Absorb the factors coming from derivatives in the unused Gaussian. -/
theorem ordinary_factor (hε : 0 < ε) (hT : 0 < T) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ x v, velocity ε n / 2 ≤ ‖v‖ →
      sc n 1 ^ m * Real.exp (-‖Y ε T 0 x v‖^2/2) ≤ C * bracket x ^ m := by
  obtain ⟨D,hD,hd⟩ := BoltzmannBlowup.Regular.poly_exp m (by norm_num : (0:ℝ)<1/2)
  refine ⟨(2/T)^m * D,by positivity,fun n x v h => ?_⟩
  have hx := bracket_pos x
  have hu := pow_le_pow_left₀ (sc_nonneg n 1) (inverse_radius hε hT x h) m
  rw [mul_pow,mul_pow] at hu
  have hu' := hu.trans (mul_le_mul_of_nonneg_left (hd _ (norm_nonneg _)) (by positivity))
  refine (mul_le_mul_of_nonneg_right hu' (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc _ (D * _),mul_assoc D,← Real.exp_add,
    show 1/2 * ‖Y ε T 0 x v‖^2 + -‖Y ε T 0 x v‖^2/2 = 0 by ring,Real.exp_zero]
  ring

/-- Trade the remaining velocity powers for the sharp weight $V^{-p}$
and a geometric bound summable over the shells. -/
theorem velocity_factor (hε : 0 < ε) (hl : -(1:ℝ)/256 ≤ d)
    (hv : ‖v‖ ≤ 4*velocity ε n) :
    sc n (-d-3*(1+speedPower)) ≤ (1+4*ε)^decayP * rate n * bracket v ^ (-decayP) := by
  have hs := sc_pos n (-d-3*(1+speedPower))
  have hb := bracket_pos v
  have ht : -d-3*(1+speedPower) + (1+speedPower)*decayP ≤ -γ := by
    unfold speedPower decayP γ
    linarith
  rw [Real.rpow_neg hb.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hu := Real.rpow_le_rpow hb.le (Data.bracket_upper hv) (by norm_num [decayP] : 0 ≤ decayP)
  rw [Real.mul_rpow (by positivity) (sc_nonneg _ _),sc_rpow] at hu
  refine (mul_le_mul_of_nonneg_left hu hs.le).trans ?_
  rw [mul_left_comm,sc_mul]
  exact mul_le_mul_of_nonneg_left (sc_le _ ht) (by positivity)

/-- A single ordinary derivative estimate with no order-dependent
threshold on the packet index. -/
theorem ordinary_shell (S : Packets) (hε : 0 < ε) (hT : 0 < T) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ d ∈ Icc (-(1:ℝ)/256) (1/128), ∀ n, (S.P n).K₀ ≤ speed n →
      (∀ v : Vel, ‖v‖ ≤ 4 * velocity ε n →
        radius n * axialScale n * bracket v ^ transportB ≤ 1) →
      ∀ x v, ‖iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d n 0)) (x,v)‖ ≤
        C * rate n * (bracket x ^ m * narrow ε T decayP 0 x v) := by
  obtain ⟨A,hA,ha⟩ := uniform_shell S hε T m
  obtain ⟨B,hB,hb⟩ := ordinary_factor hε hT m
  refine ⟨A * (1+4*ε)^decayP * B,by positivity,fun d hd n hn hw x v => ?_⟩
  have hx := bracket_pos x
  have hv := bracket_pos v
  by_cases hz : iteratedFDeriv ℝ m (Function.uncurry (shell ε T S d n 0)) (x,v) = 0
  · rw [hz,norm_zero]
    have hr := rate_pos n
    have hp := narrow_pos ε T decayP 0 x v
    positivity
  obtain ⟨hl,hu⟩ := shell_jet_support hε hn hz
  have he : sc n ((m:ℝ)-d-3*(1+speedPower)) =
      sc n (-d-3*(1+speedPower)) * (sc n 1)^m := by
    rw [sc_pow,sc_mul]
    congr 1
    ring
  have hp := sc_pos n 1
  have hr := rate_pos n
  have hb' := sc_pos n (-d-3*(1+speedPower))
  have hs := ha d hd.2 n hn 0 ⟨le_rfl,hT.le⟩ x v
  rw [he,mul_assoc A _ (Real.exp _),mul_assoc _ _ (Real.exp _)] at hs
  have ht := mul_le_mul (velocity_factor hε hd.1 hu) (hb n x v hl)
    (by positivity) (by positivity)
  exact hs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ht hA.le)
    (Data.shape_narrow (hw v hu) x ε T 0)
    (by unfold profile12; positivity) (by positivity)).trans_eq (by unfold narrow; ring))

/-- Admissible speeds and the correct spatial width on the whole tail. -/
structure Ready (ε : ℝ) (S : Packets) (N : ℕ) : Prop where
  /-- Every speed exceeds the threshold of its packet. -/
  valid : Data.Valid S N
  /-- The axial width is small enough for the transported weight. -/
  width : ∀ k, ∀ v : Vel, ‖v‖ ≤ 4*velocity ε (N+k) →
    radius (N+k) * axialScale (N+k) * bracket v ^ transportB ≤ 1

/-- A single lower cutoff works at every derivative order. -/
theorem eventually_ready (S : Packets) (hε : 0 < ε) :
    ∀ᶠ N in atTop, Ready ε S N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Data.eventually_width hε)
  filter_upwards [Data.eventually_valid S,eventually_ge_atTop k] with N hn hN
  exact ⟨hn,fun i => hk _ (hN.trans (Nat.le_add_right N i))⟩

/-- The ordinary bound required for (5.1), uniformly in the upper
cutoff and including the full data. -/
theorem ordinary_rate (hε : 0 < ε) (hT : 0 < T) (hd : d ∈ Icc (-(1:ℝ)/256) (1/128))
    (hn : Ready ε S N) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
      ‖iteratedFDeriv ℝ m (Function.uncurry (series ε T S d N 0)) (x,v)‖ ≤
        C * bracket x ^ m * narrow ε T decayP 0 x v ∧
      ∀ J, ‖iteratedFDeriv ℝ m (Function.uncurry (segment ε T S d N J 0)) (x,v)‖ ≤
        C * bracket x ^ m * narrow ε T decayP 0 x v := by
  obtain ⟨C,hC,hc⟩ := ordinary_shell S hε hT m
  refine ⟨C * tail N,mul_nonneg hC.le (tail_nonneg _),fun x v => ?_⟩
  rw [mul_assoc (C * tail N)]
  exact sum_unweighted hε hn.valid m (x,v) hC.le
    (mul_nonneg (pow_nonneg (bracket_pos x).le _) (narrow_pos _ _ _ _ _ _).le)
    (fun k => hc _ hd _ (hn.valid k) (hn.width k) x v)

end BoltzmannBlowup.Fluid.GaussianPulse.InitialEstimates
