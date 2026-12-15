module

public import BoltzmannBlowup.Moment.Defs
public import BoltzmannBlowup.Data.Analytic
public import BoltzmannBlowup.Data.IntegralTest
public import BoltzmannBlowup.Singularity.TailBound
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# The logarithmic threshold for the initial moment

For Remark 3 (`rem:schwartz`, `eq:moment`, (1.5)), the velocity power
in the moment cancels the γ in the critical exponent p. A dyadic shell
test at the endpoint and `integrable_critical_log` above it give
`supMoment_eq_top_iff_logTail`. Comparability is needed only outside
a bounded set. The estimate `supMoment_lt_top_of_extra_power` works
without a maximising line or a continuity assumption.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Asymptotics
open scoped ENNReal

namespace BoltzmannBlowup

/-- The profile V⁻ᵖ L(V)⁻ᵇ in Remark 3, with an arbitrary real logarithmic exponent. -/
def logTail (k : Kernel) (b : ℝ) (v : Vel) : ℝ :=
  1 / (bracket v ^ degree k * log (exp 1 + bracket v) ^ b)

/-- Eventual two-sided comparison on the focusing line in Remark 3. -/
def LogTailComparable (k : Kernel) (g : Vel → Vel → ℝ) (b : ℝ) : Prop :=
  ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ ∀ v, A ≤ ‖v‖ →
    c * logTail k b v ≤ g (-v) v ∧ g (-v) v ≤ C * logTail k b v

/-- Multiplication by the weight of (1.5) leaves the critical cubic tail. -/
theorem logTail_weight (k : Kernel) (b : ℝ) (v : Vel) :
    bracket v ^ k.γ * logTail k b v = (bracket v ^ 3 * log (exp 1 + bracket v) ^ b)⁻¹ := by
  have hV := bracket_pos v
  have hL := profile_log_pos v
  rw [logTail, degree, Real.rpow_add hV, Real.rpow_ofNat]
  field_simp

private theorem logTail_pos (k : Kernel) (b : ℝ) (v : Vel) : 0 < logTail k b v := by
  have hV := bracket_pos v
  have hL := profile_log_pos v
  unfold logTail
  positivity

private theorem shell_log_le {n : ℕ} {v : Vel} (hv : ‖v‖ < (2 : ℝ) ^ (n + 1))
    {b : ℝ} (hb : b ≤ 1) :
    log (exp 1 + bracket v) ^ b ≤ log (exp 1 + 4) * ((n : ℝ) + 1) := by
  have h₁ : 1 ≤ log (exp 1 + bracket v) := by
    simpa only [log_exp] using log_le_log (exp_pos 1)
      (le_add_of_nonneg_right (bracket_pos v).le)
  have h₂ : exp 1 + bracket v ≤ (exp 1 + 4) ^ (n + 1) := by
    rw [pow_succ']
    have he := exp_pos 1
    have hR : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [he] : 2 ≤ exp 1 + 4) n)
      (by positivity))
    linarith only [(shell_bracket hv).2, mul_le_mul_of_nonneg_left hR he.le]
  refine (Real.rpow_le_rpow_of_exponent_le h₁ hb).trans ?_
  rw [Real.rpow_one]
  have h := log_le_log (add_pos (exp_pos _) (bracket_pos _)) h₂
  rw [log_pow, Nat.cast_add, Nat.cast_one, mul_comm] at h
  exact h

/-- Both directions of the critical integrability test. At and below
the endpoint, the mass of successive dyadic shells dominates 1/(n+1). -/
theorem integrable_critical_log_iff (b : ℝ) :
    Integrable (fun v : Vel => (bracket v ^ 3 * log (exp 1 + bracket v) ^ b)⁻¹) ↔ 1 < b := by
  refine ⟨fun hi => lt_of_not_ge fun hb => ?_, integrable_critical_log⟩
  let C := log (exp 1 + 4)
  have hC : 0 < C := log_pos (by linarith only [exp_pos 1])
  refine not_integrable_of_shell_lower (g := fun v : Vel =>
    (bracket v ^ 3 * log (exp 1 + bracket v) ^ b)⁻¹)
    (show 0 < (64 * C)⁻¹ by positivity) ?_ hi
  intro n v _ hv
  have hV := bracket_pos v
  have hL := profile_log_pos v
  rw [← mul_inv, div_eq_mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  refine (mul_le_mul (pow_le_pow_left₀ hV.le (shell_bracket hv).2 3) (shell_log_le hv hb)
    (by positivity) (by positivity)).trans_eq ?_
  unfold C
  ring

/-- The spatial supremum in (1.5) at x = −v yields an ordinary
integral with the bracket weight. -/
theorem supMoment_ne_top_iff_integrable_peak (k : Kernel) {g : Vel → Vel → ℝ}
    (hg : Continuous (Function.uncurry g)) (hn : ∀ x v, 0 ≤ g x v)
    (hmax : ∀ x v, g x v ≤ g (-v) v) :
    supMoment k (spaceSup g) ≠ ⊤ ↔ Integrable (fun v => bracket v ^ k.γ * g (-v) v) := by
  have he (v : Vel) : spaceSup g v = ENNReal.ofReal (g (-v) v) :=
    le_antisymm (iSup_le fun x => ENNReal.ofReal_le_ofReal (hmax x v)) (le_spaceSup g _ _)
  have hp (v : Vel) : 0 ≤ bracket v ^ k.γ := Real.rpow_nonneg (bracket_pos v).le _
  have hc : Continuous (fun v : Vel => bracket v ^ k.γ * g (-v) v) :=
    ((Real.continuous_rpow_const k.nonneg).comp bracket_contDiff.continuous).mul
      (hg.comp (continuous_id.neg.prodMk continuous_id))
  simp only [supMoment, he, ← ENNReal.ofReal_mul (hp _)]
  exact lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (ae_of_all _ fun v => mul_nonneg (hp v) (hn _ _))

private theorem integrable_of_tail {f g : Vel → ℝ} {A C : ℝ} (hf : Continuous f)
    (hn : ∀ v, 0 ≤ f v) (hg : Integrable g) (hm : ∀ v, 0 ≤ g v)
    (h : ∀ v, A ≤ ‖v‖ → f v ≤ C * g v) : Integrable f := by
  refine hf.locallyIntegrable.integrable_of_isBigO_cocompact ?_ (hg.integrableAtFilter _)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Vel)).eventually_ge_atTop A] with v hv
  rw [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (hm _)]
  exact h v hv

/-- The right side of (1.5) is infinite precisely for b ≤ 1 in
the class with a focusing spatial maximum and comparable logarithmic tails. -/
theorem supMoment_eq_top_iff_logTail (k : Kernel) {g : Vel → Vel → ℝ} {b : ℝ}
    (hg : Continuous (Function.uncurry g)) (hn : ∀ x v, 0 ≤ g x v)
    (hmax : ∀ x v, g x v ≤ g (-v) v) (hc : LogTailComparable k g b) :
    supMoment k (spaceSup g) = ⊤ ↔ b ≤ 1 := by
  obtain ⟨c, C, A, hc, _, ht⟩ := hc
  let F := fun v => bracket v ^ k.γ * g (-v) v
  let B := fun v => bracket v ^ k.γ * logTail k b v
  have hw : Continuous (fun v => bracket v ^ k.γ) :=
    (Real.continuous_rpow_const k.nonneg).comp bracket_contDiff.continuous
  have hp (v : Vel) := Real.rpow_nonneg (bracket_pos v).le k.γ
  have hF : Continuous F := hw.mul (hg.comp (continuous_id.neg.prodMk continuous_id))
  have hB : Continuous B :=
    hw.mul (continuous_const.div (powers_contDiff (degree k) b).continuous fun v =>
      (mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _)
        (Real.rpow_pos_of_pos (profile_log_pos v) _)).ne')
  have hnF (v : Vel) : 0 ≤ F v := mul_nonneg (hp v) (hn _ _)
  have hnB (v : Vel) : 0 ≤ B v := mul_nonneg (hp v) (logTail_pos _ _ _).le
  have htest : Integrable B ↔ 1 < b := by
    simp only [B, logTail_weight, integrable_critical_log_iff]
  rw [← not_iff_not, not_le]
  refine (supMoment_ne_top_iff_integrable_peak k hg hn hmax).trans (Iff.trans ?_ htest)
  constructor
  · intro hi
    refine integrable_of_tail (A := A) (C := c⁻¹) hB hnB hi hnF ?_
    intro v hv
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    unfold B
    rw [mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (ht v hv).1 (hp _)
  · intro hi
    refine integrable_of_tail (A := A) (C := C) hF hnF hi hnB ?_
    intro v hv
    unfold B
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ht v hv).2 (hp _)

/-- An extra velocity power in the uniform upper bound suffices for
finiteness of the initial moment in (1.5). -/
theorem supMoment_lt_top_of_extra_power (k : Kernel) {g : Vel → Vel → ℝ} {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (h : ∀ x v, g x v ≤ C / bracket v ^ (degree k + η)) :
    supMoment k (spaceSup g) < ⊤ := by
  have hdim : (Module.finrank ℝ Vel : ℝ) < 3 + η := by
    rw [show Module.finrank ℝ Vel = 3 by simp [Vel]]
    push_cast
    exact lt_add_of_pos_right _ hη
  have hi : Integrable (fun v : Vel => C * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq hdim).const_mul C
  have hn : 0 ≤ᵐ[volume] (fun v : Vel => C * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2)) :=
    ae_of_all _ fun v => by positivity
  refine lt_of_le_of_lt ?_ ((hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral)
  apply lintegral_mono
  intro v
  have hV := bracket_pos v
  have hsup : spaceSup g v ≤ ENNReal.ofReal (C / bracket v ^ (degree k + η)) :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (h x v)
  refine (mul_le_mul_right hsup _).trans_eq ?_
  change _ = ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2))
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hV.le _), Real.rpow_div_two_eq_sqrt _
    (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)]
  change ENNReal.ofReal _ = ENNReal.ofReal (C * bracket v ^ (-(3 + η)))
  rw [show degree k + η = k.γ + (3 + η) by unfold degree; ring,
    Real.rpow_add hV, Real.rpow_neg hV.le]
  congr 1
  field_simp

/-- The speed at zero velocity is controlled by the weight in (1.5). -/
theorem speed_le_moment_weight (k : Kernel) (v : Vel) : speed k v ≤ bracket v ^ k.γ :=
  Real.rpow_le_rpow (norm_nonneg v)
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)) k.nonneg

/-- The bracket and speed weights have equivalent integrability at a
focusing maximum. Continuity controls the difference near zero velocity. -/
theorem supMoment_ne_top_iff_integrable_speed (k : Kernel) {g : Vel → Vel → ℝ}
    (hg : Continuous (Function.uncurry g)) (hn : ∀ x v, 0 ≤ g x v)
    (hmax : ∀ x v, g x v ≤ g (-v) v) :
    supMoment k (spaceSup g) ≠ ⊤ ↔ Integrable (fun v => speed k v * g (-v) v) := by
  rw [supMoment_ne_top_iff_integrable_peak k hg hn hmax]
  have hc : Continuous (fun v : Vel => g (-v) v) :=
    hg.comp (continuous_id.neg.prodMk continuous_id)
  have hp (v : Vel) : 0 ≤ speed k v := Real.rpow_nonneg (norm_nonneg _) _
  constructor
  · intro hi
    refine hi.mono' ((speed_measurable k).mul hc.measurable).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp v) (hn _ _))]
    exact mul_le_mul_of_nonneg_right (speed_le_moment_weight k v) (hn _ _)
  · intro hi
    refine integrable_of_tail (A := 1) (C := 2)
      (((Real.continuous_rpow_const k.nonneg).comp bracket_contDiff.continuous).mul hc)
      (fun v => mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (hn _ _))
      hi (fun v => mul_nonneg (hp v) (hn _ _)) ?_
    intro v hv
    have hV : bracket v ≤ 2 * ‖v‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hv]⟩
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hn _ _)
    refine (Real.rpow_le_rpow (bracket_pos v).le hV k.nonneg).trans ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (hp _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) k.le_one

end BoltzmannBlowup
