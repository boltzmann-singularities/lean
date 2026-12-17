module

public import Landau.Kernel.Conventions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Positive majorants for Coulomb potentials

The paper sums dyadic shells in §2 (`eq:kernel`) and §4 (`eq:Hj`).
We give continuous radial majorants instead. A product centred at two
different points is bounded by a function of the smaller distance. Two
translates of a single radial majorant suffice to integrate this bound.
The polar-coordinate normalisation follows the calculation in
`BoltzmannBlowup.Characteristics.LossTail` on the focusing branch of
`boltzmann-singularities/lean`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau.Kernel

/-- A nonnegative, absolutely integrable function together with a mass bound. -/
structure Bound (f : Vel → ℝ) (C : ℝ) : Prop where
  /-- Pointwise nonnegativity. -/
  nonneg : ∀ u, 0 ≤ f u
  /-- Absolute integrability for the specified representative. -/
  integrable : Integrable f
  /-- Upper bound on the integral. -/
  le : (∫ u, f u) ≤ C

namespace Bound

variable {f g : Vel → ℝ} {A B : ℝ}

/-- Relax the constant without changing the majorant. -/
theorem trans (hf : Bound f A) (h : A ≤ B) : Bound f B :=
  ⟨hf.nonneg, hf.integrable, hf.le.trans h⟩

/-- Add two nonnegative majorants. -/
theorem add (hf : Bound f A) (hg : Bound g B) :
    Bound (fun u => f u + g u) (A + B) := by
  refine ⟨fun u => add_nonneg (hf.nonneg u) (hg.nonneg u), hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.le hg.le

/-- Multiply a majorant by a nonnegative constant. -/
theorem mul (hf : Bound f A) {c : ℝ} (hc : 0 ≤ c) :
    Bound (fun u => c * f u) (c * A) := by
  refine ⟨fun u => mul_nonneg hc (hf.nonneg u), hf.integrable.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le hc

/-- Reflections and translations preserve mass. -/
theorem shift (hf : Bound f A) (a : Vel) : Bound (fun u => f (a - u)) A :=
  ⟨fun u => hf.nonneg _, hf.integrable.comp_sub_left a, by
    rw [integral_sub_left_eq_self]
    exact hf.le⟩

/-- Comparison outside a null set controls the mass and gives integrability. -/
theorem mono (hg : Bound g B) (hn : ∀ u, 0 ≤ f u)
    (hm : AEStronglyMeasurable f volume) (hl : ∀ᵐ u, f u ≤ g u) : Bound f B := by
  have h : Integrable f := hg.integrable.mono' hm (by
    filter_upwards [hl] with u hu
    rwa [Real.norm_of_nonneg (hn u)])
  exact ⟨hn, h, (integral_mono_ae h hg.integrable hl).trans hg.le⟩

/-- Two translates of a radial majorant have at most twice its mass. -/
theorem pair (hf : Bound f A) (a : Vel) :
    Bound (fun u => f u + f (a - u)) (2 * A) := by
  simpa only [two_mul] using hf.add (hf.shift a)

end Bound

/-- To compare a function of two distances with two translates, it suffices
to compare it with the radial majorant at every positive common lower bound. -/
theorem le_pair {f : ℝ → ℝ} {a u : Vel} {c : ℝ} (hn : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hu : u ≠ 0) (ha : u ≠ a)
    (h : ∀ r, 0 < r → r ≤ ‖u‖ → r ≤ ‖a - u‖ → c ≤ f r) :
    c ≤ f ‖u‖ + f ‖a - u‖ := by
  rcases le_total ‖u‖ ‖a - u‖ with h₁ | h₂
  · exact (h _ (norm_pos_iff.mpr hu) le_rfl h₁).trans
      (le_add_of_nonneg_right (hn _ (norm_nonneg _)))
  · exact (h _ (norm_pos_iff.mpr (sub_ne_zero.mpr ha.symm)) h₂ le_rfl).trans
      (le_add_of_nonneg_left (hn _ (norm_nonneg _)))

/-- Three-dimensional polar coordinates in the normalisation of the paper. -/
theorem radial_bound {f : ℝ → ℝ} {C : ℝ}
    (hn : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hi : IntegrableOn (fun r => r ^ 2 * f r) (Ioi 0))
    (hb : (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) ≤ C) :
    Bound (fun u => f ‖u‖) (4 * π * C) := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  refine ⟨fun u => hn _ (norm_nonneg u), ?_, ?_⟩
  · rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := f), hd]
    exact hi
  · rw [integral_fun_norm_addHaar (volume : Measure Vel) f, hd, hv]
    simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
    convert mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * π) using 1
    push_cast
    ring

/-- Apply the radial bound on a ball after cancellation of its Jacobian. -/
theorem radial_bound_cut {f g : ℝ → ℝ} {C m : ℝ}
    (hn : ∀ r, 0 ≤ r → 0 ≤ f r)
    (he : ∀ r, 0 < r → r ^ 2 * f r = g r)
    (hi : IntegrableOn g (Ioc 0 m))
    (hb : (∫ r in Ioc (0 : ℝ) m, g r) ≤ C) :
    Bound (fun u => (Iic m).indicator f ‖u‖) (4 * π * C) := by
  have eq : EqOn (fun r => r ^ 2 * (Iic m).indicator f r) ((Iic m).indicator g) (Ioi 0) := by
    intro r hr
    by_cases h : r ∈ Iic m
    · simp only [indicator_of_mem h, he r hr]
    · simp [indicator_of_notMem h]
  have e : Ioi (0 : ℝ) ∩ Iic m = Ioc 0 m := rfl
  refine radial_bound (fun r hr => ?_) ?_ ?_
  · by_cases h : r ∈ Iic m
    · simpa only [indicator_of_mem h] using hn r hr
    · simp only [indicator_of_notMem h, le_refl]
  · rwa [integrableOn_congr_fun eq measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet, inter_comm, e]
  · rwa [setIntegral_congr_fun measurableSet_Ioi eq, setIntegral_indicator measurableSet_Iic, e]

end Landau.Kernel
