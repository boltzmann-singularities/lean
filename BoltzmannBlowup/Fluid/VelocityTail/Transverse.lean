module

public import BoltzmannBlowup.Fluid.VelocityTail.Shell

/-!
# Transverse width of the compact positive correction

In the proof of (3.6), `eq:data`, the manuscript uses a per-shell
factor giving twelve powers of transverse decay. The compact correction
in `Pulse.cell` instead has a plateau whose width grows in packet
coordinates. The theorem `transverse_failure` shows directly why one
uses the volume of that wider support in the phase integral estimates.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.VelocityTail

open Pulse

variable {ε d : ℝ}

private theorem plateau (hε : 0 < ε) (T t : ℝ) (n : ℕ) :
    ∃ x v, ‖v‖ = velScale ε n ∧
      ‖Lift.transverse v (sc n 1 • Y ε T t x v)‖ = sc n γ / 2 ∧
      gate n (chart ε T n t x v) = 1 := by
  let y := (sc n γ / 2) • axis 0
  let v := velScale ε n • axis 1
  let x := sc n (-1) • y - ((T-t)/ε) • v
  have hv : ‖v‖ = velScale ε n := by
    unfold v
    rw [norm_smul_of_nonneg (velScale_pos hε n).le,axis_norm,mul_one]
  have hy : ‖y‖ = sc n γ / 2 := by
    unfold y
    rw [norm_smul_of_nonneg (half_pos (sc_pos n γ)).le,axis_norm,mul_one]
  have hp : sc n 1 • Y ε T t x v = y := by
    unfold x
    rw [Y,freeX,sub_add_cancel,smul_smul,sc_mul,add_neg_cancel,sc_zero,one_smul]
  have ho : ⟪y,axis 1⟫ = 0 := by
    unfold y
    rw [real_inner_smul_left]
    simp [axis,EuclideanSpace.inner_single_left,EuclideanSpace.single]
  refine ⟨x,v,hv,?_,?_⟩
  · have hi : ⟪y,v⟫ = 0 := by
      unfold v
      rw [real_inner_smul_right,ho,mul_zero]
    rw [hp,Lift.transverse,hi,zero_div,zero_smul,sub_zero,hy]
  · have hl : longitudinal n y = 1 := by
      apply longitudinal_one
      rw [hy]
      linarith only [sc_nonneg n γ,sc_le n (by norm_num [γ,β] : γ ≤ β)]
    have hw : wedge (axis 1) y = y := by
      rw [wedge,ho,zero_smul,sub_zero,real_inner_self_eq_norm_sq,axis_norm,one_pow,one_smul]
    have hr : radial (sc n (-γ) • y) = 1 := by
      apply radial.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul_of_nonneg (sc_nonneg _ _),
        hy,← sc_inv,← div_eq_inv_mul, div_le_iff₀ (sc_pos n γ)]
      change sc n γ / 2 ≤ 1 * sc n γ
      rw [one_mul]
      exact half_le_self (sc_nonneg _ _)
    have he : (chart ε T n t x v).1 = y := hp
    rw [gate,he,hl,normal_chart,show v = velScale ε n • axis 1 from rfl,
      inv_smul_smul₀ (velScale_pos hε n).ne',
      lateral,annulus_one (axis_norm _).ge (by rw [axis_norm]; norm_num),hw,hr,one_mul,one_mul]

/-- At unit normalised speed the compact gate is still one at a purely
transverse displacement R/2. There the proposed twelfth-power weight
fails at order zero for any fixed multiplicative constant. -/
theorem transverse_failure (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128)
    (T t C : ℝ) : ∀ᶠ n in atTop, ∃ x v, ‖v‖ = velScale ε n ∧
      ‖Lift.transverse v (sc n 1 • Y ε T t x v)‖ = sc n γ / 2 ∧
      C * sc n (-1) ^ d * bracket v ^ (-(3:ℝ)) *
        bracket (Lift.transverse v (sc n 1 • Y ε T t x v)) ^ (-(12:ℝ)) <
          cell ε T S d n t x v := by
  filter_upwards [eventually_core_lower S hd, (tendsto_sc (by norm_num [γ] : 0 < γ)).eventually
      (eventually_gt_atTop (4 * C))] with n hn hc
  obtain ⟨x,v,hv,ht,hg⟩ := plateau hε T t n
  refine ⟨x,v,hv,ht,?_⟩
  let y := Lift.transverse v (sc n 1 • Y ε T t x v)
  have hs : Shell ε n v := by
    rw [shell_iff hε,hv]
    exact ⟨le_rfl,by linarith only [velScale_pos hε n]⟩
  have h : C * bracket y ^ (-(12:ℝ)) < 1/2 := by
    rw [Real.rpow_neg (bracket_pos _).le,Real.rpow_ofNat,← div_eq_mul_inv,
      div_lt_iff₀ (pow_pos (bracket_pos y) 12)]
    have hh : sc n γ / 2 ≤ bracket y ^ (12:ℕ) :=
      (ht.ge.trans (norm_le_bracket y)).trans
        (le_self_pow₀ (one_le_bracket y) (by decide : 12 ≠ 0))
    linarith only [hh,hc]
  have hu := hn (chart ε T n t x v)
  rw [hg,one_mul] at hu
  refine lt_of_lt_of_le ?_ ((lower_le hε hs d).trans
    (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (pow_nonneg (velScale_pos hε n).le _))))
  have hp := sc_pos n (-1)
  have hb := bracket_pos v
  have hm := mul_lt_mul_of_pos_right h
    (by positivity : 0 < sc n (-1) ^ d * bracket v ^ (-(3:ℝ)))
  change C * _ * _ * bracket y ^ _ < _
  linarith only [hm]

end BoltzmannBlowup.Fluid.VelocityTail
