module

public import BoltzmannBlowup.Fluid.Mild.Factor

/-!
# Duhamel's formula for damped transport

Section 5, `eq:split` and `eq:remainder`. The integrating factor gives
a representation through the singular time. The representation yields
a lower bound for the auxiliary equation and an absolute upper bound
for the remainder with zero data.
The main declaration is `Damped.control`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Damped equation with the physical time scaling and a signed source. -/
structure Damped (ε T U : ℝ) (F R S : Gas) : Prop where
  /-- Continuity of the unknown on the closed slab. -/
  joint : Joint (Icc 0 U) R
  /-- Integrable forcing along each free line. -/
  integrable : ∀ y v, IntegrableOn (fun s => S s (freeX ε s y v) v) (Icc 0 U)
  /-- Differential equation at regular times. -/
  flow : Flow ε T U R (fun t x v => (ε ^ 2)⁻¹ * (S t x v - rho F t x * R t x v))

variable {ε T U B C : ℝ} {F R S : Gas}

/-- The integrating factor removes the damping without changing the initial data. -/
theorem Damped.product (d : Damped ε T U F R S) (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    {t : ℝ} (ht : t ∈ Icc 0 U) (y v : Vel) :
    R t (freeX ε t y v) v * factor ε F t (freeX ε t y v) v = R 0 y v +
      ∫ s in Icc 0 t, ((ε ^ 2)⁻¹ * S s (freeX ε s y v) v) *
        factor ε F s (freeX ε s y v) v := by
  have hc := (h.factor_joint hε hB hf).line ε y v
  have hi := IntegrableOn.mul_continuousOn ((d.integrable y v).const_mul ((ε ^ 2)⁻¹))
    hc isCompact_Icc
  have hd (s : ℝ) (hs : s ∈ regularTimes T U) := (d.flow s hs y v).mul
    (h.factor_flow hε hB hf s hs y v)
  have he : R t (freeX ε t y v) v * factor ε F t (freeX ε t y v) v =
      R 0 (freeX ε 0 y v) v * factor ε F 0 (freeX ε 0 y v) v + ∫ s in Icc 0 t,
        ((ε ^ 2)⁻¹ * S s (freeX ε s y v) v) * factor ε F s (freeX ε s y v) v := by
    refine recover_integral hT ((d.joint.line ε y v).mul hc) hi ?_ t ht
    intro s hs
    convert hd s hs using 1
    ring
  simpa only [factor_zero, freeX_zero, mul_one] using he

/-- A nonnegative forcing leaves at least the damped initial data. -/
theorem Damped.lower (d : Damped ε T U F R S) (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    (hp : ∀ s ∈ regularTimes T U, ∀ x v, 0 ≤ S s x v)
    {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    R 0 (freeX ε (-t) x v) v ≤ R t x v * factor ε F t x v := by
  let y := freeX ε (-t) x v
  have he := d.product h hε hT hB hf ht y v
  rw [show freeX ε t y v = x by unfold y; rw [freeX_add, add_neg_cancel, freeX_zero]] at he
  rw [he]
  apply le_add_of_nonneg_right
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_regularTimes T t] with s hs
  exact mul_nonneg (mul_nonneg (by positivity)
    (hp s ⟨Icc_subset_Icc le_rfl ht.2 hs.1,hs.2⟩ _ _)) (factor_pos _ _ _ _ _).le

/-- For a zero initial value and nonnegative damping, the absolute value
is bounded by the time integral of the absolute forcing. -/
theorem Damped.abs_le (d : Damped ε T U F R S) (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    (hp : ∀ s ∈ Icc 0 U, ∀ x v, 0 ≤ F s x v) (hi : ∀ x v, R 0 x v = 0)
    {t : ℝ} (ht : t ∈ Icc 0 U) (y v : Vel) :
    |R t (freeX ε t y v) v| ≤
      (ε ^ 2)⁻¹ * ∫ s in Icc 0 t, |S s (freeX ε s y v) v| := by
  have he := d.product h hε hT hB hf ht y v
  rw [hi, zero_add] at he
  have hc := (h.factor_joint hε hB hf).line ε y v
  have hs := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have hr := (d.integrable y v).mono_set hs
  have hu := IntegrableOn.mul_continuousOn (hr.const_mul ((ε ^ 2)⁻¹))
    (hc.mono hs) isCompact_Icc
  have hh := (hr.abs.const_mul ((ε ^ 2)⁻¹)).mul_const (factor ε F t (freeX ε t y v) v)
  apply le_of_mul_le_mul_right _ (factor_pos ε F t (freeX ε t y v) v)
  rw [← abs_of_pos (factor_pos ε F t (freeX ε t y v) v), ← abs_mul, he,
    abs_of_pos (factor_pos ε F t (freeX ε t y v) v), ← integral_const_mul, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hu.abs hh ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  rw [abs_mul, abs_mul, abs_of_pos (factor_pos _ _ _ _ _), abs_of_pos
    (by positivity : 0 < (ε ^ 2)⁻¹)]
  exact mul_le_mul_of_nonneg_left (h.factor_mono hε hB hf hp ht hs' _ _) (by positivity)

/-- The uniform time multiplier in the forced remainder estimate. -/
def responseConstant (ε T U L K : ℝ) : ℝ :=
  (ε ^ 2)⁻¹ * (K * L) * ∫ s in Icc 0 U, timeWeight T s

/-- This multiplier is nonnegative for all nonnegative inputs. -/
theorem responseConstant_nonneg {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (ε T U : ℝ) :
    0 ≤ responseConstant ε T U L K :=
  mul_nonneg (by positivity) (integral_nonneg (timeWeight_nonneg T))

/-- Uniform control of the solution by any comparable forcing weight. -/
theorem Damped.control {L K D : ℝ} {W : Gas} (d : Damped ε T U F R S)
    (h : KernelBounds ε T U C) (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hp : ∀ s ∈ Icc 0 U, ∀ x v, 0 ≤ F s x v)
    (hi : ∀ x v, R 0 x v = 0) (hw : FlightWeight ε U L W) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hs : ∀ s ∈ regularTimes T U, ∀ x v, |S s x v| ≤ K * D * timeWeight T s * W s x v) :
    Control U W R (responseConstant ε T U L K * D) := by
  intro t ht x v
  let y := freeX ε (-t) x v
  have he := d.abs_le h hε hT hB hf hp hi ht y v
  rw [show freeX ε t y v = x by unfold y; rw [freeX_add, add_neg_cancel, freeX_zero]] at he
  have hu := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have hL := hw.const_pos
  have hW := hw.nonneg t ht x v
  have hd := (integrableOn_timeWeight T 0 t).const_mul (K * D * (L * W t x v))
  refine he.trans ((mul_le_mul_of_nonneg_left (integral_mono_ae
    ((d.integrable y v).mono_set hu).abs hd ?_) (by positivity)).trans ?_)
  · filter_upwards [ae_regularTimes T t] with s hr
    have hk := timeWeight_nonneg T s
    have hc : W s (freeX ε s y v) v ≤ L * W t x v := by
      simpa only [y, freeX_add, sub_eq_add_neg] using hw.compare t ht s hr.1 x v
    exact (hs s ⟨hu hr.1,hr.2⟩ _ _).trans
      ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring))
  · rw [integral_const_mul]
    have hm := setIntegral_mono_set (integrableOn_timeWeight T 0 U)
      (ae_of_all _ (timeWeight_nonneg T)) (ae_of_all _ hu)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
      (by positivity)).trans_eq (by unfold responseConstant; ring)

end BoltzmannBlowup.Fluid.Mild
