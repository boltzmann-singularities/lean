module

public import BoltzmannBlowup.Fluid.Current.Density
public import BoltzmannBlowup.Fluid.Mild.Split

/-!
# The undifferentiated current

For §6 (`eq:match`) the full current must have finite L⁶ norm on
every time slice before focusing. We get a spatially integrable
representative by subtracting the Maxwellian. The velocity envelope
alone gives a spatial supremum bound on each such slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Gain
open Mild (Perturbation pulse pulse_le remainder)
open BoltzmannBlowup.Regular (norm_le_bracket)

variable {ε T U B c δ t : ℝ} {d : Bool} {F G H : Gas}

private theorem fluctuation_bound (hh : Pulse.Bounds ε T δ d H)
    (h : Perturbation ε T U B c δ d G H F)
    (hi : Moments.Integrated T G (remainder ε T G H F)) (ht : t ∈ Ico 0 T)
    (hU : T ≤ U) :
    ∃ D : ℝ, Moments.Bound 2 (F t - Moments.equilibrium) D := by
  have ht' : t ∈ Icc 0 U := ⟨ht.1, ht.2.le.trans hU⟩
  obtain ⟨C, _, hc⟩ := hi
  obtain ⟨hr, hg, _⟩ := hc t ht
  have hh' : Moments.Bound 2 (H t) δ :=
    ⟨(hh.smooth t).continuous.measurable, (hh.moment t).1, (hh.moment t).2⟩
  have hs := hh'.scale (Real.exp (T / ε ^ 2))
  have hm : Continuous (Function.uncurry (pulse ε T H F t)) :=
    h.pulse_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht', mem_univ _⟩)
  have hp := hs.mono hm.measurable le_rfl fun x v =>
    (pulse_le hh (fun s hs y w => (h.positive s hs y w).le) ht' x v).2.trans (le_abs_self _)
  have he : F t - Moments.equilibrium =
      remainder ε T G H F t + (G t - Moments.equilibrium) + pulse ε T H F t := by
    funext x v
    simp only [remainder, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact ⟨_, (hr.add hg).add hp⟩

/-- Only the fluctuation is integrated in space. The uniform gas has
zero momentum and drops out before applying Fubini's theorem. -/
theorem current_integrable (ε : ℝ) {D : ℝ} (hf : Slice F t)
    (hi : Moments.Bound 2 (F t - Moments.equilibrium) D) :
    Integrable (current ε F t) := by
  have h₁ := (hi.lower (show (1 : ℝ) ≤ 2 by norm_num)).integrable
  refine (h₁.integral_prod_left.const_mul |ε⁻¹|).mono'
    (hf.current_smooth ε).continuous.aestronglyMeasurable ?_
  filter_upwards [h₁.prod_right_ae] with x hx
  have he : ∫ v, F t x v • v = ∫ v, (F t x v - M v) • v := by
    simp only [sub_smul]
    rw [integral_sub (hf.momentum_integrable x) Expansion.integrable_M_smul,
      Expansion.integral_M_smul, sub_zero]
  rw [current, norm_smul, Real.norm_eq_abs, he]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hx
    (ae_of_all _ (fun v => ?_))) (abs_nonneg _)
  simp only [norm_smul, Real.norm_eq_abs, phaseWeight, Pi.sub_apply,
    Moments.equilibrium, Real.rpow_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_bracket _) (abs_nonneg _)

private theorem envelope_momentum (ε T t : ℝ) (x v : Vel) :
    envelope ε T t x v * bracket v =
      narrow ε T (decayP - 1) t x v + bracket v ^ (-((7 : ℝ) / 2)) := by
  have hv := bracket_pos v
  simp only [envelope, narrow, add_mul, mul_right_comm _ (bracket
    ((bracket v ^ transportB) • Y ε T t x v) ^ (-(8 : ℝ))) (bracket v)]
  rw [← Real.rpow_add_one hv.ne', ← Real.rpow_add_one hv.ne']
  norm_num [neg_sub, sub_eq_add_neg, add_comm (-decayP) 1]

/-- At fixed time strictly below the focus the transported envelope has
a bounded first moment, uniformly in position. -/
theorem envelope_first (hε : 0 < ε) (ht : t ∈ Ico 0 T) :
    ∃ D, ∀ x, IntegralBound volume (fun v => envelope ε T t x v * bracket v) D := by
  obtain ⟨A, hA, ha⟩ := narrow_mass hε (ht.1.trans ht.2.le)
    (show transportB ≤ decayP - 1 by norm_num [decayP, transportB])
    (by norm_num [decayP])
  obtain ⟨P, _, hp⟩ := polynomial_mass (show 3 < (7 : ℝ) / 2 by norm_num)
  refine ⟨A * timeScale T t ^ (-(3 - (decayP - 1)) / (1 + transportB)) + P,
    fun x => ?_⟩
  have h := ha t ⟨ht.1, ht.2.le.trans (le_add_of_nonneg_right zero_le_one)⟩ ht.2.ne x
  simp_rw [envelope_momentum]
  refine (h.add hp (measurable_narrow ..)).enlarge (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hA.le (decay_le_one transportB_pos.le _))
    (Real.rpow_nonneg (timeScale_pos ht.2.ne).le _)

private theorem current_bounded (hε : 0 < ε) (ht : t ∈ Ico 0 T) (hU : T ≤ U)
    (hB : 0 ≤ B) (h : Perturbation ε T U B c δ d G H F) :
    ∃ D, ∀ x, ‖current ε F t x‖ ≤ D := by
  obtain ⟨D, hd⟩ := envelope_first hε ht
  refine ⟨|ε⁻¹| * (B * D), fun x => ?_⟩
  have hp : IntegralBound volume (fun v => ‖F t x v • v‖) (B * D) := by
    refine (hd x).dom hB (fun v => ?_)
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul (h.bound t ⟨ht.1, ht.2.le.trans hU⟩ x v)
      (norm_le_bracket v) (norm_nonneg _) (mul_nonneg hB (Gain.envelope_pos ..).le)
  rw [current, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    ((le_abs_self _).trans hp.abs_le)) (abs_nonneg _)

/-- Integrability and a supremum bound imply a finite L⁶ norm on infinite space. -/
theorem mem_six {u : Vel → Vel} (hi : Integrable u) {D : ℝ} (hd : ∀ x, ‖u x‖ ≤ D) :
    MemLp u 6 volume := by
  refine (integrable_norm_rpow_iff hi.aestronglyMeasurable (by norm_num) (by norm_num)).mp ?_
  have he : (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) := by norm_num
  simp_rw [he, Real.rpow_natCast]
  refine (hi.norm.const_mul (D ^ 5)).mono'
    ((continuous_id.pow 6).comp_aestronglyMeasurable hi.aestronglyMeasurable.norm)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖u x‖ ^ 6), pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd x) _) (norm_nonneg _)

/-- The full current is in L⁶ on every pre-focusing slice. -/
theorem current_six (hε : 0 < ε) (ht : t ∈ Ico 0 T) (hU : T ≤ U)
    (hB : 0 ≤ B) (hh : Pulse.Bounds ε T δ d H)
    (h : Perturbation ε T U B c δ d G H F)
    (hi : Moments.Integrated T G (remainder ε T G H F)) (hf : Slice F t) :
    MemLp (current ε F t) 6 volume := by
  obtain ⟨_, hb⟩ := fluctuation_bound hh h hi ht hU
  obtain ⟨_, hd⟩ := current_bounded hε ht hU hB h
  exact mem_six (current_integrable ε hf hb) hd

end BoltzmannBlowup.Fluid.Current
