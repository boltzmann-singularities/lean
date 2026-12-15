module

public import BoltzmannBlowup.Fluid.LerayMicro.AcousticEnergy

/-!
# Velocity integration in the acoustic endpoint terms

The rational density cutoff and the velocity cutoff in Remark 4
(`sec:conclude`) contribute separate errors. The first is controlled by
the local fluctuation energy times the small truncated-invariant bound.
The second is controlled by a Gaussian moment and the same energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Endpoint

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy Source

/-- The integrand of the truncated moment with its scale included. -/
def observed (W : Vel → ℝ) (ε : ℝ) (F : Gas) (t : ℝ) (x v : Vel) :=
  Renormalized.normalized beta F t (x,v) * (W v * cutoff ε v) / ε

/-- The linearised integrand before velocity integration. -/
def leading (W : Vel → ℝ) (H : Gas) (t : ℝ) (x v : Vel) := 2 * sqrtM v * H t x v * W v

variable {ε t : ℝ} {F : Gas} {x v : Vel} {W : Vel → ℝ}

/-- The Taylor error is small after the division by ε. -/
theorem taylor (hε : 0 < ε) (hf : 0 ≤ F t x v) :
    |Renormalized.normalized beta F t (x,v) / ε - 2 * sqrtM v * fluct ε F t x v| ≤
      20 * ε * fluct ε F t x v ^ 2 := by
  have hs := sqrtM_pos v
  let a := Real.sqrt (F t x v / M v)
  have hh : fluct ε F t x v = sqrtM v * (a-1) / ε := by
    unfold a
    rw [fluct,Real.sqrt_div' _ (M_pos v).le]
    change _ = sqrtM v * (Real.sqrt (F t x v) / sqrtM v - 1) / ε
    rw [mul_sub,mul_div_cancel₀ _ hs.ne',mul_one]
  have hβ : |beta (F t x v / M v) - 2*(a-1)| ≤ 20 * (a-1)^2 := by
    have he := beta_quadratic (Real.sqrt_nonneg (F t x v / M v))
    rw [Real.sq_sqrt (div_nonneg hf (M_pos v).le)] at he
    exact he
  have he : Renormalized.normalized beta F t (x,v) / ε -
      2 * sqrtM v * fluct ε F t x v =
      M v / ε * (beta (F t x v / M v) - 2*(a-1)) := by
    rw [hh,Renormalized.normalized]
    dsimp only
    field_simp
    linarith only [congrArg (fun y => y * (a-1)) (sqrtM_sq v)]
  rw [he,abs_mul,abs_of_nonneg (div_nonneg (M_pos _).le hε.le)]
  refine (mul_le_mul_of_nonneg_left hβ (div_nonneg (M_pos v).le hε.le)).trans_eq ?_
  rw [hh,div_pow,mul_pow,sqrtM_sq]
  field_simp

/-- Discarding the tail of the equilibrium test loses only an
order ε² Gaussian moment. -/
theorem tail_bound (hε : 0 < ε) (v : Vel) (f : ℝ) (W : Vel → ℝ) :
    |2 * sqrtM v * f * W v * (cutoff ε v - 1)| ≤
      ε^2 * (tail W v + f^2) := by
  have hh := cutoff_error hε.le v
  rw [abs_sub_comm] at hh
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  have he : |2 * sqrtM v * f * W v| * ‖v‖^8 ≤ tail W v + f^2 := by
    rw [← abs_of_nonneg (show 0 ≤ ‖v‖^8 by positivity),← abs_mul,abs_le,tail,← sqrtM_sq v]
    exact ⟨by linarith only [sq_nonneg (‖v‖^8 * W v * sqrtM v + f)],
      by linarith only [sq_nonneg (‖v‖^8 * W v * sqrtM v - f)]⟩
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ε)]

/-- The two pointwise errors for the observed moment. -/
theorem pointwise (hε : 0 < ε) (hf : 0 ≤ F t x v)
    (hw : W = energy ∨ ∃ j, W = coord j) :
    |observed W ε F t x v - leading W (fluct ε F) t x v| ≤
      (20 * coefficient ε + ε^2) * fluct ε F t x v ^ 2 + ε^2 * tail W v := by
  let b := Renormalized.normalized beta F t (x,v) / ε
  let f := fluct ε F t x v
  let s := 2 * sqrtM v * f
  have hb : |b - s| ≤ 20 * ε * f ^ 2 := taylor hε hf
  have hc : |(b-s) * (W v * cutoff ε v)| ≤ 20 * coefficient ε * f ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (cut_bound hε hw v) (sq_nonneg f)]
  have he : observed W ε F t x v - leading W (fluct ε F) t x v =
      (b-s) * (W v * cutoff ε v) + s*W v*(cutoff ε v - 1) := by
    change _ - s * W v = _
    unfold observed b
    ring
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add hc (tail_bound hε v f W)).trans_eq ?_)
  change _ = _ * f^2 + _
  ring

/-- Measurability of the scaled integrand on one spatial fibre. -/
theorem observed_meas (hm : Measurable (F t x)) (hw : Measurable W) (ε : ℝ) :
    Measurable (observed W ε F t x) :=
  ((continuous_M.measurable.mul (beta_meas.comp (hm.div continuous_M.measurable))).mul
    (hw.mul (cutoff_smooth ε).continuous.measurable)).div_const ε

/-- The zeroth-order integrand is absolutely integrable under the
single L² bound on the velocity fibre. -/
theorem leading_int {H : Gas} (hw : Function.HasTemperateGrowth W)
    (hh : MemLp (H t x) 2 volume) : Integrable (leading W H t x) := by
  have hi := ((observed_root hw).scale 2).memLp.integrable_mul hh
  exact hi.congr (ae_of_all _ fun v => by
    simp only [leading,Pi.mul_apply]
    ring)

/-- The velocity-integrated approximation at almost every position. -/
theorem fibre (hε : 0 < ε) (hm : Measurable (F t x))
    (hn : ∀ᵐ v, 0 ≤ F t x v) (hh : MemLp (fluct ε F t x) 2 volume)
    (hw : W = energy ∨ ∃ j, W = coord j) :
    Integrable (observed W ε F t x) ∧
    |moment ε F W (t,x) - linear W (fluct ε F) t x| ≤
      (20 * coefficient ε + ε^2) * density (fluct ε F) (t,x) + ε^2 * ∫ v, tail W v := by
  have hg := (mode hw).growth
  have hi := hh.integrable_sq.const_mul (20 * coefficient ε + ε^2)
  have hj := (show Integrable (tail W) volume from integrable_mul_M (tail_growth hg)).const_mul (ε^2)
  have ht := leading_int (H := fluct ε F) (t := t) (x := x) hg hh
  let d := observed W ε F t x - leading W (fluct ε F) t x
  have he : ∀ᵐ v, ‖d v‖ ≤ (20 * coefficient ε + ε^2) * fluct ε F t x v ^ 2 +
      ε^2 * tail W v := by
    filter_upwards [hn] with v hv
    rw [Real.norm_eq_abs]
    exact pointwise hε hv hw
  have hd : Integrable d :=
    (hi.add hj).mono' ((observed_meas hm hg.1.continuous.measurable ε).aestronglyMeasurable.sub
      ht.aestronglyMeasurable) he
  have ho : Integrable (observed W ε F t x) := by
    simpa only [d,sub_add_cancel] using hd.add ht
  refine ⟨ho,?_⟩
  have heq : moment ε F W (t,x) = ∫ v, observed W ε F t x v := (integral_div ..).symm
  rw [heq,← Real.norm_eq_abs]
  change ‖(∫ v, observed W ε F t x v) - ∫ v, leading W (fluct ε F) t x v‖ ≤ _
  rw [← integral_sub ho ht]
  refine (norm_integral_le_integral_norm d).trans
    ((integral_mono_ae hd.norm (hi.add hj) he).trans_eq ?_)
  rw [integral_add' hi hj,integral_const_mul,integral_const_mul]
  rfl

end BoltzmannBlowup.Fluid.LerayMicro.Endpoint
