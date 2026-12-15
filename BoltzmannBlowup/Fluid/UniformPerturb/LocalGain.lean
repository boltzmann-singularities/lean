module

public import BoltzmannBlowup.Fluid.UniformPerturb.NarrowGain

/-!
# Localized gain for a spatial difference

We use the mixed estimate of `eq:gain` on both broad terms, and
the sharper time dependence of `eq:plane` only when the first
input is narrow. The latter contribution acquires a factor 1/K
when divided by the full derivative weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

/-- A bound for each undifferentiated envelope paired with the
critical tail centred at the same position. -/
theorem critical_gain (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) :
    ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x v,
      Bound (critical x) (envelope ε T t x) v (C * timeWeight T t * critical x v) := by
  have h := mixed_gain (j := decayP) (i := decayP) (h := 3+transportB) (l := 9/2)
    (μ := 1) (ν := 0) (d := 3+transportB) hε hT zero_le_one le_rfl le_rfl zero_le_one
    (by norm_num [decayQ,decayP]) (by norm_num [decayP]) (by norm_num [transportB])
    (by norm_num [decayQ,decayP]) (by norm_num [decayP]) (by norm_num)
    (by norm_num) le_rfl (by norm_num [transportB]) (by norm_num [decayP,transportB])
  simp only [mixed_eq_envelope,add_zero] at h
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,fun t ht x v => ?_⟩
  refine IntegralBound.mono (hc t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v) (fun p => ?_)
  rw [QplusTerm,QplusTerm,abs_of_pos (mul_pos (show 0 < critical x _ from (broad_pos ..))
    (Gain.envelope_pos ..))]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (narrow_pos ..).le)
    (Gain.envelope_pos ..).le

private theorem add_first {f g h : Vel → ℝ} (hf : Bound f h v A) (hg : Bound g h v B)
    (hfm : Measurable f) (hhm : Measurable h) :
    Bound (fun u => f u + g u) h v (A+B) := by
  refine IntegralBound.add_of_le hf hg (measurable_term hfm hhm _) (fun p => ?_)
  simp only [QplusTerm,add_mul]
  exact abs_add_le ..

/-- Bound the sum of the two tails with the same centre. -/
theorem tails_gain (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) :
    ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x v,
      Bound (tails x) (envelope ε T t x) v (C * timeWeight T t * tails x v) := by
  obtain ⟨A,hA,ha⟩ := critical_gain hε hT hU
  obtain ⟨B,hB,hb⟩ := gain_spatial hε hT
  refine ⟨max A B,lt_max_of_lt_left hA,fun t ht x v => ?_⟩
  have hu : Bound (broad (9/2) transportB x) (envelope ε T t x) v
      (B*timeWeight T t*broad (9/2) transportB x v) := by
    refine IntegralBound.mono (hb t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v) (fun p => ?_)
    rw [QplusTerm,QplusTerm,abs_of_pos (mul_pos (broad_pos ..) (Gain.envelope_pos ..))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (narrow_pos ..).le)
      (Gain.envelope_pos ..).le
  refine (add_first (ha t ht x v) hu (measurable_broad ..) (measurable_envelope ..)).enlarge ?_
  rw [tails,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left ..) (timeWeight_nonneg ..)) (broad_pos ..).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (timeWeight_nonneg ..)) (broad_pos ..).le)

/-- Sum of derivative profiles at the two positions of a difference. -/
def both (ε T K t : ℝ) (x y v : Vel) :=
  localWeight ε T K t x v + localWeight ε T K t y v

/-- The coefficient in the linearized estimate. The constant A is
independent of K and C need only be chosen after K. -/
def factor (ε T K A C t : ℝ) (v : Vel) :=
  A/K * rate ε T t v + C * timeWeight T t

/-- Positivity of the sum of weights. -/
theorem both_pos (hK : 0 ≤ K) (ε T t : ℝ) (x y v : Vel) : 0 < both ε T K t x y v :=
  add_pos (localWeight_pos hK ..) (localWeight_pos hK ..)

/-- Nonnegativity of the source coefficient. -/
theorem factor_nonneg (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ε T t : ℝ) (v : Vel) : 0 ≤ factor ε T K A C t v :=
  add_nonneg (mul_nonneg (div_nonneg hA hK) (rate_nonneg ..))
    (mul_nonneg hC (timeWeight_nonneg ..))

private theorem algebra {r k u w Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hu : 0 ≤ u) (hw : 0 ≤ w) (hz : K*(u+w) ≤ Z) :
    A * (r+k) * (u+w) + K * 2 * 1 * (B * k * w) ≤
      (A/K * r + (A+2*B)*k) * Z := by
  have hK' := zero_lt_one.trans_le hK
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left hK (show 0 ≤ A*k*(u+w) by positivity)
  have h₂ : 0 ≤ K*B*k*u := by positivity
  have he : A/K * r * (K * (u+w)) = A*r*(u+w) := by field_simp
  rw [add_mul (A / K * r)]
  linarith only [h₁,h₂,he]

/-- Localized difference profile paired with a possibly shifted
solution. The constants work for every K ≥ 1. -/
theorem local_gain (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) :
    ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∀ K ≥ 1, ∀ t ∈ regularTimes T U,
      ∀ x y : Vel, ‖x-y‖ ≤ 1 → ∀ v,
      Bound (localWeight ε T K t x) (envelope ε T t y) v
        (factor ε T K A C t v * both ε T K t x y v) := by
  obtain ⟨A,hA,ha⟩ := narrow_gain hε hT hU
  obtain ⟨B,hB,hb⟩ := tails_gain hε hT hU
  refine ⟨A,hA,A+2*B,by positivity,fun K hK t ht x y hxy v => ?_⟩
  have hK' := zero_lt_one.trans_le hK
  have hd := (hb t ht y v).dom (F := fun u => K * tails x u) (G := envelope ε T t y)
    (show 0 ≤ K*2 by positivity) zero_le_one (fun u => by
      rw [abs_of_pos (mul_pos hK' (tails_pos ..)),mul_assoc]
      exact mul_le_mul_of_nonneg_left (tails_shift hxy _) hK'.le)
    (fun _ => by rw [abs_of_pos (Gain.envelope_pos ..),one_mul])
  refine (add_first (ha t ht x y v) hd (measurable_narrow ..) (measurable_envelope ..)).enlarge
    (algebra hA.le hB.le hK (rate_nonneg ..) (timeWeight_nonneg ..)
      (tails_pos ..).le (tails_pos ..).le ?_)
  rw [both,localWeight,localWeight,mul_add]
  exact add_le_add (le_add_of_nonneg_left (narrow_pos ..).le)
    (le_add_of_nonneg_left (narrow_pos ..).le)

/-- The same gain estimate for the sum of the two local profiles. -/
theorem both_gain (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) :
    ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∀ K ≥ 1, ∀ t ∈ regularTimes T U,
      ∀ x y : Vel, ‖x-y‖ ≤ 1 → ∀ v,
      Bound (both ε T K t x y) (envelope ε T t y) v
        (3 * factor ε T K A C t v * both ε T K t x y v) := by
  obtain ⟨A,hA,C,hC,hg⟩ := local_gain hε hT hU
  refine ⟨A,hA,C,hC,fun K hK t ht x y hxy v => ?_⟩
  refine (add_first (hg K hK t ht x y hxy v) (hg K hK t ht y y (by simp) v)
    (measurable_localWeight ..) (measurable_envelope ..)).enlarge ?_
  have hK' := zero_le_one.trans hK
  have h := mul_nonneg (factor_nonneg hK' hA.le hC.le ε T t v)
    (localWeight_pos hK' ε T t x v).le
  unfold both
  linarith only [h]

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
