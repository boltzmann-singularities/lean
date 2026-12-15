module

public import BoltzmannBlowup.Fluid.LerayEntropy.MacroEnergy

/-!
# A centered renormalization for the leading transport equation

For the distributional stress identity of Remark 4 in `sec:conclude`
the rational normalizer below has a globally quadratic approximation
in the square-root variable. Its derivative has the decay required by
the renormalized equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

/-- Renormalization centered at equilibrium, with derivative one there. -/
def beta (s : ℝ) := 2 * (s - 1) / (1+s)

/-- Derivative on the nonnegative half-line. -/
def gamma (s : ℝ) := 4 / (1+s)^2

/-- The centered rational cutoff is an admissible renormalization. -/
theorem normalizer : Renormalized.Normalizer beta gamma := by
  refine ⟨?_,?_,4,by norm_num,?_⟩
  · intro s hs
    have hd : 0 < 1 + s := add_pos_of_pos_of_nonneg zero_lt_one hs
    have h := (((hasDerivAt_id' s).sub_const 1).const_mul 2).div
      ((hasDerivAt_id' s).const_add 1) hd.ne'
    convert h.hasDerivWithinAt (s := Ici 0) using 1
    · rfl
    · unfold gamma
      ring
  · unfold gamma
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun s hs => pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one hs).ne')
  · intro s hs
    have ht : 1 ≤ 1 + s := le_add_of_nonneg_right hs
    have hd := zero_lt_one.trans_le ht
    unfold gamma
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hd)
      ((Real.sqrt_le_iff.mpr ⟨hd.le,le_self_pow₀ ht (by norm_num)⟩).trans
        (le_self_pow₀ ht (by norm_num)))

/-- Quadratic error in the square-root fluctuation variable. -/
theorem beta_error (r : ℝ) (hr : 0 ≤ r) :
    |beta (r^2) - 2 * (r-1)| ≤ (r-1)^2 := by
  have he : beta (r^2) - 2 * (r-1) = -(2*r*(r-1)^2 / (1+r^2)) := by
    unfold beta
    field_simp
    ring
  rw [he,abs_neg,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [mul_nonneg (sq_nonneg (r-1)) (sq_nonneg (r-1))])

/-- The normalized endpoint terms are first-order perturbations. -/
theorem beta_bound (r : ℝ) (hr : 0 ≤ r) : |beta (r^2)| ≤ 4 * |r-1| := by
  have he : beta (r^2) = (2*(r+1)/(1+r^2)) * (r-1) := by
    unfold beta
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*(r+1)/(1+r^2))]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [sq_nonneg (r-1),sq_nonneg r])) (abs_nonneg _)

/-- Uniform bound on the source multiplier. -/
theorem gamma_bound (r : ℝ) : |gamma (r^2)| ≤ 4 := by
  unfold gamma
  rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg r,sq_nonneg (r^2)]

/-- Uniform bound after absorption of a square root of the particle density. -/
theorem gamma_root (r : ℝ) (hr : 0 ≤ r) : |gamma (r^2) * r| ≤ 2 := by
  unfold gamma
  rw [abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (r-1),sq_nonneg r,sq_nonneg (r^2)]

/-- Lipschitz estimate at equilibrium for the absorbed multiplier. -/
theorem gamma_error (r : ℝ) (hr : 0 ≤ r) :
    |gamma (r^2) * r - 1| ≤ 4 * |r-1| := by
  have he : gamma (r^2) * r - 1 =
      (1 - 3*r - r^2 - r^3) / (1+r^2)^2 * (r-1) := by
    unfold gamma
    field_simp
    ring
  rw [he,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (1+r^2)^2)]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (abs_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (r-1),sq_nonneg (r^2-r),sq_nonneg r,sq_nonneg (r^2)]
  · nlinarith only [hr,sq_nonneg r,sq_nonneg (r^2),pow_nonneg hr 3]

variable {ε t : ℝ} {F : Gas} {x v : Vel}

/-- The square-root ratio is nonnegative. -/
theorem ratio_nonneg (a : ℝ) (v : Vel) :
    0 ≤ Real.sqrt a / sqrtM v :=
  div_nonneg (Real.sqrt_nonneg _) (sqrtM_pos _).le

/-- The density ratio is the square of the square-root ratio. -/
theorem ratio_square {a : ℝ} (ha : 0 ≤ a) (v : Vel) :
    (Real.sqrt a / sqrtM v)^2 = a / M v := by
  rw [div_pow,Real.sq_sqrt ha,sqrtM_sq]

/-- Rewriting the square-root increment in the physical normalization. -/
theorem ratio_delta (hε : 0 < ε) (F : Gas) (t : ℝ) (x v : Vel) :
    sqrtM v * (Real.sqrt (F t x v)/sqrtM v - 1) = ε * fluct ε F t x v := by
  rw [fluct,mul_div_cancel₀ _ hε.ne',mul_sub,mul_div_cancel₀ _ (sqrtM_pos _).ne',mul_one]

/-- Normalized endpoint values are small in a Gaussian-weighted norm. -/
theorem endpoint_bound (hε : 0 < ε) (hv : 0 ≤ F t x v) :
    |Renormalized.normalized beta F t (x,v)| ≤
      4 * ε * (sqrtM v * |fluct ε F t x v|) := by
  have hs := sqrtM_pos v
  let r := Real.sqrt (F t x v)/sqrtM v
  have he : sqrtM v * |r-1| = ε * |fluct ε F t x v| := by
    rw [← abs_of_pos hs,← abs_mul, ratio_delta hε,abs_mul,abs_of_pos hε]
  change |M v * beta (F t x v / M v)| ≤ _
  rw [← ratio_square hv,abs_mul,abs_of_pos (M_pos _),← sqrtM_sq]
  refine (mul_le_mul_of_nonneg_left (beta_bound r (ratio_nonneg ..)) (sq_nonneg _)).trans_eq ?_
  linear_combination 4 * sqrtM v * he

/-- The transport density linearizes with a quadratic error. -/
theorem transport_bound (hε : 0 < ε) (hv : 0 ≤ F t x v) :
    |Renormalized.normalized beta F t (x,v) / ε -
      2 * sqrtM v * fluct ε F t x v| ≤ ε * fluct ε F t x v ^ 2 := by
  have hs := sqrtM_pos v
  let r := Real.sqrt (F t x v)/sqrtM v
  have he : sqrtM v * (r-1) = ε * fluct ε F t x v := ratio_delta hε F t x v
  have hu : Renormalized.normalized beta F t (x,v) / ε -
      2 * sqrtM v * fluct ε F t x v = (sqrtM v)^2 / ε * (beta (r^2) - 2*(r-1)) := by
    change M v * beta (F t x v / M v) / ε - _ = _
    rw [← ratio_square hv,← sqrtM_sq]
    change sqrtM v ^ 2 * beta (r^2) / ε - _ = _
    field_simp
    linear_combination 2 * he
  rw [hu,abs_mul,abs_of_pos (by positivity : 0 < sqrtM v ^ 2 / ε)]
  refine (mul_le_mul_of_nonneg_left (beta_error r (ratio_nonneg ..)) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div,← mul_pow,he,mul_pow]
  field_simp

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
