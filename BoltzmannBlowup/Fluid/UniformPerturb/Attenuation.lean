module

public import BoltzmannBlowup.Fluid.UniformPerturb.Increments
public import BoltzmannBlowup.Fluid.Mild.Attenuation

/-!
# Uniform attenuation of the incoming pulse

The spatial decay of the regular family and the signed remainder permits
one choice of the fast-flight estimate before the pulse is selected.
This proves the zeroth-order estimate preceding `eq:error` on the
whole closed interval, crossing the exceptional time if necessary.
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

/-- Separating the fluctuation into broad and narrow profiles with
coefficients independent of the member. -/
theorem Family.profiles (h : Family ε T U B D G) :
    ∃ L > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ Icc 0 U, ∀ x v, |F t x v - M v| ≤
        L * broad (9/2) transportB x v + B * D * narrow ε T decayP t x v := by
  obtain ⟨E,hE,he⟩ := h.regular.spatial
  have hB := h.radius
  have hD := h.size
  refine ⟨E+B*D,by positivity,?_⟩
  rintro a H F ⟨ha,c,δ,d,_,hd,_,hf⟩ t ht x v
  have hg : |G a t x v - M v| ≤ E * broad (9/2) transportB x v := by
    refine (he a ha t ht x v).trans ?_
    rw [mul_right_comm,mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (rapid_spatial t x v)) hE.le
    have hv := bracket_pos v
    rw [← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (decay_mono transportB_lt_one.le _) (by positivity)
  have hl := mul_le_mul_of_nonneg_left hd hB.le
  have hr := (hf.remainder_bound t ht x v).trans
    (mul_le_mul_of_nonneg_right hl (broad_pos ..).le)
  have hp := (hf.pulse_bound t ht x v).trans
    (mul_le_mul_of_nonneg_right hl (narrow_pos ..).le)
  rw [show F t x v - M v =
      (G a t x v - M v) + Mild.remainder ε T (G a) H F t x v + pulse ε T H F t x v by
    simp only [Mild.remainder,Pi.sub_apply]; ring,add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hg hr)) hp)

/-- The undifferentiated density error has an integrable broad majorant
and a narrow mass which will be integrated first over the flight. -/
theorem Family.density (h : Family ε T U B D G) :
    ∃ L > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ regularTimes T U, ∀ x, |rho F t x - 1| ≤
        L * bracket x ^ (-transportB) + B * D * mass (narrow ε T decayP t x) := by
  obtain ⟨E,hE,he⟩ := h.profiles
  obtain ⟨L,hL,hl⟩ := broad_mass transportB_pos.le
    (by norm_num [transportB] : 3 + transportB < 9 / 2)
  obtain ⟨_,_,hn⟩ := narrow_mass_time h.knudsen h.focus.le
    (by norm_num [decayQ,decayP] : decayQ ≤ decayP) (by norm_num [decayP])
  obtain ⟨_,hk⟩ := kernel_bounds h.knudsen h.focus.le h.upper
  refine ⟨E*L,by positivity,?_⟩
  intro a H F hm t ht x
  have hb := he hm t ht.1 x
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have hw := hf.toSolution.weighted
  have hi := (hk.number h.radius.le hw ht x).integrable (hw.joint.measurable ht.1 x)
  have hp : IntegralBound volume (narrow ε T decayP t x) (mass (narrow ε T decayP t x)) :=
    IntegralBound.of_nonneg (fun _ => (narrow_pos ..).le)
      ((hn t (Icc_subset_Icc le_rfl h.upper ht.1) ht.2 x).integrable (measurable_narrow ..)) le_rfl
  have hr := ((hl x).const_mul hE.le).add (hp.const_mul (mul_nonneg h.radius.le h.size))
    ((measurable_broad ..).const_mul E)
  rw [rho,mass,← integral_M,← integral_sub hi integrable_M,mul_assoc E]
  exact (hr.mono hb).abs_le

/-- Integrated excess density on any flight, including flights crossing
the focus. The flight integral discards at most one exceptional time. -/
theorem Family.attenuation (h : Family ε T U B D G) :
    ∃ L > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ Icc 0 U, ∀ x v, |action ε F t x v - t| ≤ L * bracket v ^ (-transportB) := by
  obtain ⟨E,hE,he⟩ := h.density
  obtain ⟨J,hJ,hj⟩ := spatial_flight_integral h.knudsen (h.focus.le.trans h.reach)
  obtain ⟨K,hK,hk⟩ := narrow_flight_integral h.knudsen
  have hB := h.radius
  have hD := h.size
  refine ⟨E*J+B*D*K,by positivity,?_⟩
  intro a H F hm t ht x v
  have hb := he hm
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have h₁ := (hj t ht x v).const_mul hE.le
  have h₂ := (hk T t x v).const_mul (mul_nonneg hB.le hD)
  have hm' : Measurable (fun s => E * bracket (freeX ε (s - t) x v) ^ (-transportB)) := by
    unfold bracket freeX
    fun_prop
  rw [action_defect h.knudsen h.focus.le h.upper hB.le hf.toSolution.weighted ht,
    add_mul,mul_assoc E,mul_assoc (B*D)]
  refine ((h₁.add h₂ hm').mono_ae ?_).abs_le
  filter_upwards [ae_regularTimes T t] with s hs
  exact (hb s ⟨Icc_subset_Icc le_rfl ht.2 hs.1,hs.2⟩ _).trans (le_abs_self _)

/-- A positive lower bound and fast-particle asymptotics for the entire
absorption multiplier, uniform through the continuation interval. -/
theorem Family.absorption (h : Family ε T U B D G) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ Icc 0 U, ∀ x v,
        c ≤ coefficient ε T F t x v ∧ coefficient ε T F t x v ≤ Real.exp (T / ε^2) ∧
          |coefficient ε T F t x v - leading ε T t| ≤ C * bracket v ^ (-transportB) := by
  obtain ⟨L,hL,hl⟩ := h.attenuation
  obtain ⟨K,hk⟩ := kernel_bounds h.knudsen h.focus.le h.upper
  have hε := h.knudsen
  let Z := B * K * ∫ s in Icc 0 U, timeWeight T s
  refine ⟨Real.exp (T / ε^2 - (ε^2)⁻¹ * Z),Real.exp (T / ε^2)*(ε^2)⁻¹*L,
    Real.exp_pos _,by positivity,?_⟩
  intro a H F hm t ht x v
  have he := hl hm t ht x v
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have hn := Perturb.action_nonneg hf ht x v
  have hu := hk.action_le hε h.radius.le hf.toSolution.weighted ht x v
  exact ⟨Real.exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (by positivity)) _),
    coefficient_le hn,coefficient_error ht.1 hn he⟩

end BoltzmannBlowup.Fluid.UniformPerturb
