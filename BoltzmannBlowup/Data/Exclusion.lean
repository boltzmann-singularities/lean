module

public import BoltzmannBlowup.Data.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.FieldSimp

/-!
# Comparison with polynomially weighted data

In §1.3, the value of (1.2), `eq:datum`, on the line `x = -v` rules out
a finite weighted supremum when the sum of the two powers exceeds the
critical tail exponent. `datum_weighted_tendsto` gives the limit there
and `datum_weighted_unbounded` specialises to the powers in §1.3.
-/

@[expose] public section
noncomputable section

open Filter

namespace BoltzmannBlowup

/-- The weighted value of (1.2) diverges along the maximising line as
soon as the two exponents together exceed the tail power. -/
theorem datum_weighted_tendsto (k : Kernel) {d μ ν : ℝ} (hd : 0 < d)
    (hp : degree k < μ + ν) :
    Tendsto (fun v : Vel => bracket (-v) ^ μ * bracket v ^ ν * datum k d (-v) v)
      (Bornology.cobounded Vel) atTop := by
  have hv : Tendsto bracket (Bornology.cobounded Vel) atTop :=
    tendsto_atTop_mono (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
      tendsto_norm_cobounded_atTop
  have he : Tendsto (fun v : Vel => Real.exp 1 + bracket v) (Bornology.cobounded Vel) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (Real.exp_pos _).le) hv
  let s := μ + ν - degree k
  have hs : 0 < s := sub_pos.mpr hp
  refine tendsto_atTop.mpr fun M => ?_
  have hM : 0 < d / (|M| + 1) := by positivity
  have ht := he.eventually ((isLittleO_log_rpow_rpow_atTop (9/10) (half_pos hs)).bound hM)
  filter_upwards [ht, hv.eventually_ge_atTop (Real.exp 1 + 2)] with v hl hb
  have hV := bracket_pos v
  have hL := profile_log_pos v
  have h₁ : (Real.exp 1 + bracket v) ^ (s/2) ≤ bracket v ^ s := by
    have hb' : Real.exp 1 + bracket v ≤ bracket v ^ 2 := by nlinarith [Real.exp_pos 1]
    refine (Real.rpow_le_rpow (by positivity) hb' (half_pos hs).le).trans_eq ?_
    rw [← Real.rpow_natCast_mul hV.le]
    congr 1
    push_cast
    ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hl
  have h₂ := hl.trans (mul_le_mul_of_nonneg_left h₁ hM.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h₂
  have h₃ : bracket (-v) = bracket v := by simp [bracket]
  refine ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)).trans ?_
  rw [h₃, ← Real.rpow_add hV, show μ + ν = s + degree k by unfold s; ring, Real.rpow_add hV]
  simp only [datum, neg_add_cancel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one, profile]
  have hP := Real.rpow_pos_of_pos hV (degree k)
  have hQ := Real.rpow_pos_of_pos hL (9/10)
  field_simp
  linarith only [h₂]

/-- The weights used for comparison in §1.3 cannot have a finite
supremum for the prescribed positive datum. -/
theorem datum_weighted_unbounded (k : Kernel) {d μ ν : ℝ} (hd : 0 < d)
    (hμ : 1 < μ) (hν : 2 + k.γ < ν) :
    ¬ BddAbove (Set.range (fun z : Vel × Vel =>
      bracket z.1 ^ μ * bracket z.2 ^ ν * datum k d z.1 z.2)) := by
  rintro ⟨M,hM⟩
  have ht := datum_weighted_tendsto k hd (μ := μ) (ν := ν) (by unfold degree; linarith)
  obtain ⟨v,hv⟩ := (ht.eventually (eventually_gt_atTop M)).exists
  exact hv.not_ge (hM ⟨(-v,v),rfl⟩)

end BoltzmannBlowup
