module

public import BoltzmannBlowup.Fluid.LerayMicro.Strong
public import BoltzmannBlowup.Fluid.LerayEntropy.Dynamic

/-!
# The first factor of the renormalised source

The multiplier applied in Remark 4 (`sec:conclude`) is flat at ratio
one. Multiplying it by the square root preserves boundedness at large
ratios and gives linear coefficient one in the square-root fluctuation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- Deviation of the first square-root factor after absorption of
the renormalising multiplier. -/
def observable (s : ℝ) := gamma s * Real.sqrt s - 1

/-- First variation of the bounded observable about equilibrium. -/
def first (ε : ℝ) (F : Gas) : Gas := fun t x v =>
  sqrtM v * observable (F t x v / M v) / ε

variable {s r ε : ℝ}

/-- The derivative of the rational renormalisation takes values in
the unit interval on nonnegative densities. -/
theorem gamma_bounds (hs : 0 ≤ s) : gamma s ∈ Icc (0:ℝ) 1 := by
  have ht : 4*s ≤ (1+s)^2 := by linarith only [sq_nonneg (1-s)]
  constructor
  · unfold gamma
    positivity
  · rw [gamma,div_le_iff₀ (by positivity : 0 < (1+s)^4)]
    linarith only [pow_le_pow_left₀ (by positivity) ht 2]

/-- The first square-root factor is bounded by two globally. -/
theorem gamma_root (hr : 0 ≤ r) : gamma (r^2) * r ≤ 2 := by
  have hu : gamma (r^2) ≤ 4*r^2 / (1+r^2)^2 := by
    unfold gamma
    field_simp
    linarith only [mul_nonneg (sq_nonneg r) (sq_nonneg (1-r^2))]
  have ht : 2*r ≤ 1+r^2 := by linarith only [sq_nonneg (1-r)]
  refine (mul_le_mul_of_nonneg_right hu hr).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg r),sq_nonneg r]

/-- Flatness of the normaliser at ratio one gives a quadratic
error even after multiplication by the square root. -/
theorem flat (hr : 0 ≤ r) : (1 - gamma (r^2)) * r ≤ 2 * (r-1)^2 := by
  let u := 4*r^2/(1+r^2)^2
  have he : gamma (r^2) = u^2 := by
    unfold gamma u
    rw [div_pow,← pow_mul]
    ring
  have h₁ : r * (r+1)^2 ≤ (1+r^2)^2 := by
    linarith only [mul_nonneg (sq_nonneg (r-1)) (show 0 ≤ 1+r+r^2 by positivity)]
  rw [he]
  refine (mul_le_mul_of_nonneg_right
    (show 1-u^2 ≤ 2*(1-u) by linarith only [sq_nonneg (1-u)]) hr).trans ?_
  unfold u
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (r-1))]

/-- The velocity-weighted approximation theorem applies to the
absorbed square root. -/
theorem linearised : Linearised observable 1 := by
  have hm : Measurable gamma := by unfold gamma; fun_prop
  refine ⟨(hm.mul measurable_id.sqrt).sub measurable_const,2,by norm_num,fun s hs => ?_⟩
  have hh := gamma_bounds hs
  have hr := Real.sqrt_nonneg s
  have hb := gamma_root hr
  have he := flat hr
  rw [Real.sq_sqrt hs] at hb he
  unfold observable
  have hn := mul_nonneg hh.1 hr
  have hl := mul_le_mul_of_nonneg_right hh.2 hr
  constructor
  · exact abs_le.mpr ⟨by linarith only [hn],by linarith only [hb]⟩
  · rw [abs_of_nonpos (by linarith only [hl] :
      gamma s * Real.sqrt s - 1 - 1 * (Real.sqrt s - 1) ≤ 0)]
    linarith only [he]

/-- The first correction has the exact coefficient required by
the collision invariant cancellation. -/
theorem first_identity (hε : 0 < ε) (F : Gas) (t : ℝ) (x v : Vel) :
    gamma (F t x v / M v) * Real.sqrt (F t x v) =
      sqrtM v + ε * first ε F t x v := by
  rw [first,mul_div_cancel₀ _ hε.ne',observable,Real.sqrt_div' _ (M_pos _).le]
  change gamma _ * _ = sqrtM v + sqrtM v * (gamma _ * (_ / sqrtM v) - 1)
  have hp := sqrtM_pos v
  field_simp
  ring

/-- The second correction is the original square-root fluctuation. -/
theorem second_identity (hε : 0 < ε) (F : Gas) (t : ℝ) (x v : Vel) :
    Real.sqrt (F t x v) = sqrtM v + ε * fluct ε F t x v := by
  rw [fluct,mul_div_cancel₀ _ hε.ne',add_sub_cancel]

/-- The small factor ε squared can be traded for a bounded amplitude
against a Gaussian. -/
theorem first_scaled {D : ℝ} (hε : 0 < ε)
    (hd : ∀ s ≥ 0, observable s ^ 2 ≤ D * min 1 ((Real.sqrt s - 1)^2))
    {F : Gas} {p : ST × Vel} (hf : 0 ≤ field F p) :
    ε^2 * field (first ε F) p ^ 2 ≤ D * M p.2 * amplitude ε (fluct ε F) p := by
  rw [amplitude_ratio hε,field,first,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne'),
    mul_pow,sqrtM_sq]
  exact (mul_le_mul_of_nonneg_left
    (hd (field F p / M p.2) (div_nonneg hf (M_pos _).le)) (M_pos p.2).le).trans_eq (by ring)

end BoltzmannBlowup.Fluid.LerayMicro.Source
