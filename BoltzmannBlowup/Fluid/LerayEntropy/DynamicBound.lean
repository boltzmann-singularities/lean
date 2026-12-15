module

public import BoltzmannBlowup.Fluid.LerayEntropy.DynamicCut
public import BoltzmannBlowup.Fluid.LerayMicro.Linearised

/-!
# Expansion of the centered renormalization

Remark 4, `sec:conclude`. The difference quotient of the
nonlinear part is a bounded observable linearizing with coefficient
one in the square-root variable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Dynamic

open Energy Expansion Averaging LerayAveraging

/-- The rational cutoff is admissible in the renormalized equation. -/
theorem normalizer : Renormalized.Normalizer beta gamma := by
  refine ⟨?_,?_,16,by norm_num,?_⟩
  · intro s hs
    have hp := add_pos_of_pos_of_nonneg zero_lt_one (show 0 ≤ s from hs)
    have hh := ((((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1)
      hp.ne').pow 3).const_mul (16/3)).sub_const (2/3)
    convert hh.hasDerivWithinAt (s := Ici 0) using 1
    · rfl
    · unfold gamma
      norm_num [Pi.div_apply]
      field_simp
  · unfold gamma
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).div
      ((continuousOn_const.add continuousOn_id).pow 4)
      (fun s hs => pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one hs).ne')
  · intro s hs
    have h : 0 ≤ s := hs
    have ht : 1 ≤ 1 + s := le_add_of_nonneg_right hs
    have hd := zero_lt_one.trans_le ht
    have hm : Real.sqrt (1+s) ≤ 1+s :=
      Real.sqrt_le_iff.mpr ⟨hd.le,le_self_pow₀ ht (by norm_num)⟩
    unfold gamma
    rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    have he := mul_le_mul (pow_le_pow_left₀ h (le_add_of_nonneg_left zero_le_one) 2)
      hm (Real.sqrt_nonneg _) (sq_nonneg (1+s))
    linarith only [he,pow_le_pow_right₀ ht (show 3 ≤ 4 from by decide)]

/-- Measurability of the rational cutoff. -/
theorem beta_meas : Measurable beta := by unfold beta; fun_prop

private theorem mono (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≤ 6) :
    x^k ≤ (1+x^2)^3 := by
  rcases le_total x 1 with h | h
  · exact (pow_le_one₀ hx h).trans (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (pow_le_pow_right₀ h hk).trans ?_
    rw [show 6 = 2 * 3 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _

private def first (x : ℝ) :=
  2*(x+1)*(7*x^4+4*x^2+1)/(3*(1+x^2)^3)

private def second (x : ℝ) :=
  -2*(3*x^5-4*x^4-2*x^3-6*x^2-x-2)/(3*(1+x^2)^3)

private def third (x : ℝ) :=
  -(x+1)^3*(3*x^2+1)/(3*(1+x^2)^3)

private theorem decomposition (x : ℝ) :
    beta (x^2) = first x * (x-1) ∧
    beta (x^2) - 2*(x-1) = second x * (x-1)^2 ∧
    second x * (x-1) - (x-1) = third x * (x-1)^2 := by
  unfold beta first second third
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

private theorem first_bound {x : ℝ} (hx : 0 ≤ x) : |first x| ≤ 20 := by
  unfold first
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 3*(1+x^2)^3),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [mono x hx 0 (by decide),pow_nonneg hx 0,
    mono x hx 1 (by decide),pow_nonneg hx 1,
    mono x hx 2 (by decide),pow_nonneg hx 2,
    mono x hx 3 (by decide),pow_nonneg hx 3,
    mono x hx 4 (by decide),pow_nonneg hx 4,
    mono x hx 5 (by decide),pow_nonneg hx 5,mono x hx 6 (by decide),pow_nonneg hx 6]

private theorem second_bound {x : ℝ} (hx : 0 ≤ x) : |second x| ≤ 20 := by
  unfold second
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 3*(1+x^2)^3),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [mono x hx 0 (by decide),pow_nonneg hx 0,
    mono x hx 1 (by decide),pow_nonneg hx 1,
    mono x hx 2 (by decide),pow_nonneg hx 2,
    mono x hx 3 (by decide),pow_nonneg hx 3,
    mono x hx 4 (by decide),pow_nonneg hx 4,
    mono x hx 5 (by decide),pow_nonneg hx 5,
    mono x hx 6 (by decide),pow_nonneg hx 6]

private theorem quotient_bound {x : ℝ} (hx : 0 ≤ x) : |second x * (x-1)| ≤ 20 := by
  unfold second
  rw [div_mul_eq_mul_div]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 3*(1+x^2)^3),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [mono x hx 0 (by decide),pow_nonneg hx 0,
    mono x hx 1 (by decide),pow_nonneg hx 1,
    mono x hx 2 (by decide),pow_nonneg hx 2,
    mono x hx 3 (by decide),pow_nonneg hx 3,
    mono x hx 4 (by decide),pow_nonneg hx 4,
    mono x hx 5 (by decide),pow_nonneg hx 5,mono x hx 6 (by decide),pow_nonneg hx 6]

private theorem third_bound {x : ℝ} (hx : 0 ≤ x) : |third x| ≤ 20 := by
  unfold third
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 3*(1+x^2)^3),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [mono x hx 0 (by decide),pow_nonneg hx 0,
    mono x hx 1 (by decide),pow_nonneg hx 1,
    mono x hx 2 (by decide),pow_nonneg hx 2,
    mono x hx 3 (by decide),pow_nonneg hx 3,
    mono x hx 4 (by decide),pow_nonneg hx 4,
    mono x hx 5 (by decide),pow_nonneg hx 5,
    mono x hx 6 (by decide),pow_nonneg hx 6]

/-- Linear endpoint estimate. -/
theorem beta_linear {x : ℝ} (hx : 0 ≤ x) : |beta (x^2)| ≤ 20 * |x-1| := by
  rw [(decomposition x).1,abs_mul]
  exact mul_le_mul_of_nonneg_right (first_bound hx) (abs_nonneg _)

/-- Globally bounded Taylor remainder at the required scale. -/
theorem beta_quadratic {x : ℝ} (hx : 0 ≤ x) :
    |beta (x^2) - 2*(x-1)| ≤ 20 * (x-1)^2 := by
  rw [(decomposition x).2.1,abs_mul,abs_sq]
  exact mul_le_mul_of_nonneg_right (second_bound hx) (sq_nonneg _)

/-- The density observable has linear coefficient two. -/
theorem beta_linearised : LerayMicro.Linearised beta 2 := by
  refine ⟨beta_meas,20,by norm_num,fun s hs => ⟨?_,?_⟩⟩
  · have hu : 0 ≤ s / (1+s) := by positivity
    have hl : s / (1+s) ≤ 1 := (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left zero_le_one)
    rw [beta,abs_le]
    constructor <;> linarith only [pow_nonneg hu 3, pow_le_one₀ hu hl (n := 3)]
  · simpa only [Real.sq_sqrt hs] using beta_quadratic (Real.sqrt_nonneg s)

/-- The coefficient left after factoring one square-root increment from the
nonlinear part of the flux is a bounded observable with linear coefficient one. -/
theorem quadratic_linearised :
    LerayMicro.Linearised (fun s => (beta s - 2 * (Real.sqrt s - 1)) /
      (Real.sqrt s - 1)) 1 := by
  refine ⟨by have := beta_meas; fun_prop,20,by norm_num,fun s hs => ?_⟩
  let x := Real.sqrt s
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : (beta s - 2 * (x - 1)) / (x - 1) = second x * (x-1) := by
    have hb := (decomposition x).2.1
    rw [show x^2 = s from Real.sq_sqrt hs] at hb
    rw [hb]
    by_cases h : x - 1 = 0
    · simp [h]
    rw [sq,← mul_assoc,mul_div_cancel_right₀ _ h]
  change |(beta s - 2 * (x - 1)) / (x - 1)| ≤ _ ∧ _
  change _ ∧ |(beta s - 2 * (x - 1)) / (x - 1) - 1 * (x - 1)| ≤ _
  rw [he,one_mul,(decomposition x).2.2,abs_mul (third x),abs_sq]
  exact ⟨quotient_bound hx,mul_le_mul_of_nonneg_right (third_bound hx) (sq_nonneg _)⟩

end BoltzmannBlowup.Fluid.LerayEntropy.Dynamic
