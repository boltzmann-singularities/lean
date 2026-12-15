module

public import BoltzmannBlowup.Fluid.Capped.Basic
public import BoltzmannBlowup.Fluid.Capped.Mixed
public import BoltzmannBlowup.Fluid.Gain.Polynomial
public import BoltzmannBlowup.Fluid.Mild.Kernel
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Positive form of the capped collision operator

Moving a constant loss rate to the left of the approximate `eq:BE` gives a
positive jump term. The mass in its mixed gain estimate is controlled by the
denominator, yielding linear growth in the velocity supremum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n r B A : ℝ} {f g : Vel → ℝ}

/-- The velocity class used at a fixed time and position. -/
structure Slice (B : ℝ) (f : Vel → ℝ) : Prop where
  /-- Strict positivity of the bound. -/
  pos : 0 < B
  /-- Measurability of the representative. -/
  meas : Measurable f
  /-- Nonnegative representative. -/
  nonneg : ∀ v, 0 ≤ f v
  /-- Uniform velocity decay. -/
  upper : ∀ v, f v ≤ B * bracket v ^ (-(12:ℝ))

/-- Nondecreasing dependence on the radius of the velocity class. -/
theorem Slice.enlarge (hf : Slice A f) (hab : A ≤ B) : Slice B f :=
  ⟨hf.pos.trans_le hab, hf.meas, hf.nonneg, fun v => (hf.upper v).trans
    (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (bracket_pos _).le _))⟩

/-- Bounds for absolute values with weaker decay. -/
theorem Slice.decay (hf : Slice B f) {m : ℝ} (hm : m ≤ 12) (v : Vel) :
    |f v| ≤ B * bracket v ^ (-m) := by
  rw [abs_of_nonneg (hf.nonneg v)]
  exact (hf.upper v).trans (mul_le_mul_of_nonneg_left (Gain.decay_mono hm _) hf.pos.le)

/-- The velocity class has integrable mass. -/
theorem Slice.integrable (hf : Slice B f) : Integrable f :=
  ((Gain.integrable_bracket (by norm_num : (3:ℝ) < 12)).const_mul B).mono'
    hf.meas.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hf.decay le_rfl v)

/-- Mass is nonnegative on the velocity class. -/
theorem Slice.mass_nonneg (hf : Slice B f) : 0 ≤ Fluid.mass f := integral_nonneg hf.nonneg

/-- Nonnegative gain. -/
theorem Slice.gain (hf : Slice B f) (v : Vel) : 0 ≤ Qplus f f v :=
  integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)

/-- Initial data and reference Maxwellian share a single velocity bound. -/
theorem Data.common {d : Vel → Vel → ℝ} (hd : Data d) :
    ∃ B, Slice B M ∧ ∀ x, Slice B (d x) := by
  obtain ⟨A,hA,ha⟩ := hd.upper
  obtain ⟨c,hc,hc'⟩ := hd.lower
  have hm : Slice (A/c) M := by
    refine ⟨by positivity, continuous_M.measurable, fun v => (M_pos v).le, fun v => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact (hc' 0 v).trans (ha 0 v)
  refine ⟨A/c+A, hm.enlarge (le_add_of_nonneg_right hA.le), fun x => ?_⟩
  have h : Slice A (d x) := by
    refine ⟨hA, ?_, fun v => (mul_pos hc (M_pos v)).le.trans (hc' x v), ha x⟩
    exact hd.continuous.measurable.comp (show Measurable (fun v : Vel => (x,v)) by fun_prop)
  exact h.enlarge (le_add_of_nonneg_left hm.pos.le)

/-- The cap denominator is strictly positive. -/
theorem denominator (hn : 0 < n) (hr : 0 ≤ r) : 0 < 1 + r/n := by positivity

/-- The capping factor is positive. -/
theorem factor_pos (hn : 0 < n) (hr : 0 ≤ r) : 0 < factor n r :=
  inv_pos.mpr (denominator hn hr)

/-- The capping factor does not increase absolute values. -/
theorem factor_le (hn : 0 < n) (hr : 0 ≤ r) : factor n r ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg hr hn.le))

/-- The effective mass is uniformly bounded by the cap. -/
theorem capped_mass (hn : 0 < n) (hr : 0 ≤ r) : factor n r * r ≤ n := by
  rw [factor, inv_mul_le_iff₀ (denominator hn hr), add_mul, div_mul_cancel₀ _ hn.ne']
  exact le_add_of_nonneg_left (by positivity)

/-- Constant collision frequency moved to the left hand side. -/
def frequency (ε n : ℝ) := (ε^2)⁻¹ * n

/-- The collision frequency is positive. -/
theorem frequency_pos (hε : 0 < ε) (hn : 0 < n) : 0 < frequency ε n := by
  unfold frequency
  positivity

/-- Positive right hand side after adding the constant loss rate. -/
def jump (ε n : ℝ) (f : Vel → ℝ) (v : Vel) :=
  factor n (mass f) * (frequency ε n * f v + (ε^2)⁻¹ * Qplus f f v)

/-- Multiplying out the denominator in the jump formula. -/
theorem Slice.jump_mul (hf : Slice B f) (ε : ℝ) (hn : 0 < n) (v : Vel) :
    (1 + mass f / n) * jump ε n f v =
      frequency ε n * f v + (ε^2)⁻¹ * Qplus f f v := by
  rw [jump, factor, ← mul_assoc, mul_inv_cancel₀ (denominator hn hf.mass_nonneg).ne', one_mul]

/-- Recover the signed collision term from the jump formula. -/
theorem Slice.jump_eq (hf : Slice B f) (ε : ℝ) (hn : 0 < n) (v : Vel) :
    jump ε n f v = frequency ε n * f v +
      (ε ^ 2)⁻¹ * factor n (mass f) * Q f f v := by
  apply mul_left_cancel₀ (denominator hn hf.mass_nonneg).ne'
  rw [hf.jump_mul ε hn, Mild.Q_self, frequency, factor]
  rw [mul_add, ← mul_assoc _ _ (Qplus f f v - f v * mass f),
    mul_left_comm _ (ε^2)⁻¹ (1 + mass f / n)⁻¹, mul_inv_cancel₀ (denominator hn hf.mass_nonneg).ne']
  field_simp
  ring

/-- Nonnegativity of the right hand side. -/
theorem Slice.jump_nonneg (hf : Slice B f) (hε : 0 < ε) (hn : 0 < n) (v : Vel) :
    0 ≤ jump ε n f v :=
  mul_nonneg (factor_pos hn hf.mass_nonneg).le (add_nonneg
    (mul_nonneg (frequency_pos hε hn).le (hf.nonneg _)) (mul_nonneg (by positivity) (hf.gain _)))

/-- Linear growth constant for the positive right hand side. -/
def growth (ε n : ℝ) := 131073 * frequency ε n

/-- The growth constant is positive. -/
theorem growth_pos (hε : 0 < ε) (hn : 0 < n) : 0 < growth ε n :=
  mul_pos (by norm_num) (frequency_pos hε hn)

/-- Linear growth in the velocity supremum, independent of the local mass. -/
theorem Slice.jump_bound (hf : Slice B f) (hε : 0 < ε) (hn : 0 < n) (v : Vel) :
    jump ε n f v ≤ growth ε n * B * bracket v ^ (-(12:ℝ)) := by
  let W := B * bracket v ^ (-(12:ℝ))
  have hW : 0 ≤ W := (hf.nonneg v).trans (hf.upper v)
  have hν := frequency_pos hε hn
  have hα := factor_pos hn hf.mass_nonneg
  have hq : Qplus f f v ≤ 131072 * mass f * W := (le_abs_self _).trans
    (mixed_gain hf.pos.le hf.meas hf.integrable hf.nonneg hf.upper v).abs_le
  calc
    _ ≤ factor n (mass f) * (frequency ε n * W +
        (ε^2)⁻¹ * (131072 * mass f * W)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hf.upper _) hν.le)
        (mul_le_mul_of_nonneg_left hq (by positivity))) hα.le
    _ = factor n (mass f) * (frequency ε n * W) +
        (factor n (mass f) * mass f) * ((ε^2)⁻¹ * (131072 * W)) := by ring
    _ ≤ 1 * (frequency ε n * W) + n * ((ε^2)⁻¹ * (131072 * W)) :=
      add_le_add (mul_le_mul_of_nonneg_right (factor_le hn hf.mass_nonneg) (by positivity))
        (mul_le_mul_of_nonneg_right (capped_mass hn hf.mass_nonneg) (by positivity))
    _ = _ := by unfold growth frequency W; ring

end BoltzmannBlowup.Fluid.Capped
