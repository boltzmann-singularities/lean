module

public import BoltzmannBlowup.Fluid.Current.Squared
public import BoltzmannBlowup.Fluid.Space.Tails

/-!
# Weighted velocity pairing for the current

For §6 (`eq:match`) we estimate the first velocity moment as a
functional on phase functions with finite weighted square integral.
The functional is bounded because multiplying the inverse square
weight by \(|v|^2\) leaves an integrable power of the bracket.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Gain
open BoltzmannBlowup.Regular (norm_le_bracket)

private def test (v : Vel) := ‖v‖ * bracket v ^ (-(21 : ℝ) / 8)

private theorem test_integrable : Integrable (fun v => test v ^ 2) := by
  have hm : Measurable test := by unfold test bracket; fun_prop
  refine (integrable_bracket (show 3 < (13 : ℝ) / 4 by norm_num)).mono'
    (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun v => ?_))
  have h := bracket_pos v
  rw [Real.norm_of_nonneg (sq_nonneg _), test, mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_bracket v) 2) (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_natCast, ← Real.rpow_add h]
  norm_num

private theorem velocity_pair {p q : Vel → ℝ} (hp : MemLp p 2 volume) (hq : MemLp q 2 volume) :
    (∫ v, |p v| * |q v|) ^ 2 ≤ (∫ v, p v ^ 2) * ∫ v, q v ^ 2 := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := p) (g := q) (μ := volume)
    (by simpa only [ENNReal.ofReal_ofNat] using hp)
    (by simpa only [ENNReal.ofReal_ofNat] using hq)
  have hs : (∫ v, |p v| * |q v|) ≤
      Real.sqrt (∫ v, p v ^ 2) * Real.sqrt (∫ v, q v ^ 2) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h
  refine (pow_le_pow_left₀ (integral_nonneg (fun _ => by positivity)) hs 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem first_moment {f : Vel → Vel → ℝ} {x : Vel}
    (hf : Measurable (f x)) (hs : Integrable (fun v => square f (x,v))) :
    ‖∫ v, f x v • v‖ ^ 2 ≤ (∫ v, test v ^ 2) * ∫ v, square f (x,v) := by
  let q := fun v => bracket v ^ ((21 : ℝ) / 8) * f x v
  have hq (v : Vel) : square f (x,v) = q v ^ 2 := by
    rw [square, show q v = _ from rfl, mul_pow,
      ← Real.rpow_mul_natCast (bracket_pos _).le]
    norm_num
  have hn (v : Vel) : ‖f x v • v‖ = |test v| * |q v| := by
    have h := bracket_pos v
    rw [norm_smul, Real.norm_eq_abs, ← abs_mul, test]
    simp only [q, ← mul_assoc]
    rw [mul_assoc ‖v‖, ← Real.rpow_add h]
    norm_num [abs_mul, mul_comm ‖v‖]
  have hp : MemLp test 2 volume :=
    (memLp_two_iff_integrable_sq (by unfold test bracket; fun_prop)).mpr test_integrable
  have hx : MemLp q 2 volume := by
    refine (memLp_two_iff_integrable_sq (by unfold q bracket; fun_prop)).mpr ?_
    simpa only [hq] using hs
  have hi := norm_integral_le_integral_norm (μ := volume) (fun v => f x v • v)
  simp_rw [hn] at hi
  simp_rw [hq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans (velocity_pair hp hx)

variable {ε D : ℝ} {f : Vel → Vel → ℝ} {u : Vel → Vel}

/-- The spatial L² cost of the first moment is bounded by the weighted phase cost. -/
private theorem moment_norm (hm : Measurable (Function.uncurry f))
    (hf : IntegralBound (volume.prod volume) (square f) D) (hu : Continuous u)
    (he : ∀ x, u x = ε⁻¹ • ∫ v, f x v • v) :
    MemLp u 2 volume ∧
      (eLpNorm u 2 volume).toReal ≤ Real.sqrt (ε⁻¹ ^ 2 * (∫ v, test v ^ 2) * D) := by
  let A := ε⁻¹ ^ 2 * ∫ v, test v ^ 2
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hi := hf.integrable (square_measurable hm)
  have hv := hi.integral_prod_left.const_mul A
  have hh : ∀ᵐ x, ‖u x‖ ^ 2 ≤ A * ∫ v, square f (x,v) := by
    filter_upwards [hi.prod_right_ae] with x hx
    rw [he x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, show A = _ from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (first_moment (Moments.slice_meas hm x) hx) (sq_nonneg _)
  have hiu : Integrable (fun x => ‖u x‖ ^ 2) :=
    hv.mono' (hu.norm.pow 2).aestronglyMeasurable
      (hh.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hu' := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr hiu
  refine ⟨hu', ?_⟩
  rw [real_eLpNorm_eq hu' (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_ofNat]
  refine Real.sqrt_le_sqrt ((integral_mono_ae hiu hv hh).trans ?_)
  rw [integral_const_mul, ← integral_prod _ hi]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf.abs_le) ha

/-- Uniform L² estimate of the first moments for a family of controlled errors. -/
theorem controlled_moment (ε : ℝ) {C : ℝ} (hC : 0 < C) :
    ∃ B > (0 : ℝ), ∀ T t f u, Control ε T t f C → Measurable (Function.uncurry f) →
      Continuous u → (∀ x, u x = ε⁻¹ • ∫ v, f x v • v) →
        MemLp u 2 volume ∧ (eLpNorm u 2 volume).toReal ≤ B := by
  obtain ⟨D, _, hd⟩ := controlled_square hC
  refine ⟨Real.sqrt (ε⁻¹ ^ 2 * (∫ v, test v ^ 2) * D) + 1, by positivity,
    fun T t f u h hm hu he => ?_⟩
  obtain ⟨hi, hb⟩ := moment_norm hm (hd ε T t f h) hu he
  exact ⟨hi, hb.trans (le_add_of_nonneg_right zero_le_one)⟩

end BoltzmannBlowup.Fluid.Current
