module

public import BoltzmannBlowup.Fluid.LerayAveraging.Basic
public import BoltzmannBlowup.Fluid.LerayEntropy.Production

/-!
# Concentration and dispersion for square-root fluctuations

In the Leray limit of Remark 4 (`sec:conclude`), we split the
fluctuation energy using the local velocity integral `density`.
The weight `fraction` is one where ε² times this integral reaches
a small positive threshold. Transport will prevent concentration
of the energy on that set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- A time slab with all positions and velocities. -/
abbrev full (U : ℝ) : Measure (ST × Vel) := (slab U).prod volume

/-- Energy of a velocity profile at a given time and place. -/
def density (H : Gas) (z : ST) := ∫ v, H z.1 z.2 v ^ 2

/-- Fraction of the energy assigned to the possible concentration. -/
def fraction (ε τ : ℝ) (H : Gas) (z : ST) :=
  min 1 (ε^2 * density H z / τ)

/-- Energy assigned to the region of possible concentration. -/
def high (ε τ : ℝ) (H : Gas) (p : ST × Vel) :=
  fraction ε τ H p.1 * field H p ^ 2

/-- Excess energy above a separable velocity envelope. -/
def excess (W : Vel → ℝ) (H : Gas) (p : ST × Vel) :=
  max 0 (field H p ^ 2 - density H p.1 * W p.2)

/-- Measurability and the uniform bound in phase L². We extend the
solutions before applying this criterion so it applies at all times. -/
structure Control (C : ℝ) (H : Gas) : Prop where
  /-- Joint measurability. -/
  meas : Measurable (field H)
  /-- The bound holds on every slice. -/
  slice : ∀ t, SquareBound (volume.prod volume) (Function.uncurry (H t)) C

variable {H : Gas} {C ε τ U R : ℝ} {W : Vel → ℝ}

/-- Nonnegativity of the density, also where the defining integral diverges. -/
theorem density_nonneg (H : Gas) (z : ST) : 0 ≤ density H z :=
  integral_nonneg fun _ => sq_nonneg _

/-- The local weight is bounded by one and by ε² times the energy
density divided by the threshold. -/
theorem fraction_bounds (hτ : 0 < τ) (ε : ℝ) (H : Gas) (z : ST) :
    0 ≤ fraction ε τ H z ∧ fraction ε τ H z ≤ 1 ∧
      fraction ε τ H z ≤ ε^2 * density H z / τ :=
  ⟨le_min zero_le_one (div_nonneg (mul_nonneg (sq_nonneg _) (density_nonneg ..)) hτ.le),
    min_le_left .., min_le_right ..⟩

/-- Outside the high component the scaled energy density is bounded. -/
theorem low_density (hτ : 0 < τ) (ε : ℝ) (H : Gas) (z : ST) :
    (1 - fraction ε τ H z) * (ε^2 * density H z) ≤ τ := by
  rcases le_total (ε^2 * density H z) τ with h | h
  · exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (density_nonneg ..))
      (sub_le_self _ (fraction_bounds hτ ε H z).1)).trans h
  · rw [fraction,min_eq_left ((one_le_div hτ).mpr h),sub_self,zero_mul]
    exact hτ.le

/-- Nonnegativity of the high component. -/
theorem high_nonneg (hτ : 0 < τ) (ε : ℝ) (H : Gas) (p : ST × Vel) :
    0 ≤ high ε τ H p :=
  mul_nonneg (fraction_bounds hτ ε H p.1).1 (sq_nonneg _)

/-- The high component is bounded by the original energy. -/
theorem high_le (hτ : 0 < τ) (ε : ℝ) (H : Gas) (p : ST × Vel) :
    high ε τ H p ≤ field H p ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _) (fraction_bounds hτ ε H p.1).2.1

/-- The excess is always nonnegative. -/
theorem excess_nonneg (W : Vel → ℝ) (H : Gas) (p : ST × Vel) : 0 ≤ excess W H p :=
  le_max_left ..

/-- Envelope plus excess controls the fluctuation energy. -/
theorem envelope (W : Vel → ℝ) (H : Gas) (p : ST × Vel) :
    field H p ^ 2 ≤ excess W H p + density H p.1 * W p.2 :=
  sub_le_iff_le_add.mp (le_max_right ..)

/-- The time slab with all phase points is a restriction of volume. -/
theorem full_eq (U : ℝ) :
    full U = volume.restrict ((Icc 0 U ×ˢ (univ : Set Vel)) ×ˢ univ) := by
  rw [full,slab,Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ]
  rfl

/-- Monotonicity of time slabs. -/
theorem full_mono {T : ℝ} (h : U ≤ T) : full U ≤ full T :=
  Measure.prod_mono (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc_right h) le_rfl) le_rfl) le_rfl

/-- The local space-time cylinder is dominated by the full measure. -/
theorem cylinder_le (U R : ℝ) : cylinder U R ≤ full U :=
  Measure.prod_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) le_rfl

/-- The fully localised phase box is dominated by the full measure. -/
theorem phaseBox_le (U R : ℝ) : phaseBox U R ≤ full U :=
  Measure.prod_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
    Measure.restrict_le_self

/-- Assemble a nonnegative integral on a slab from uniform bounds on
every time slice. -/
theorem full_integral {u : ST × Vel → ℝ} (hU : 0 ≤ U) (hm : Measurable u)
    (hn : ∀ p, 0 ≤ u p)
    (h : ∀ t : ℝ, Integrable (fun z : Phase => u ((t,z.1),z.2)) (volume.prod volume) ∧
      (∫ z : Phase, u ((t,z.1),z.2) ∂volume.prod volume) ≤ C) :
    Integrable u (full U) ∧ (∫ p, u p ∂full U) ≤ U*C := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) (volume : Measure Vel)
  have hi : IntegrableOn (fun _ => C) (Icc 0 U) := continuousOn_const.integrableOn_Icc
  let v := u ∘ (MeasurableEquiv.prodAssoc (α := ℝ) (β := Vel) (γ := Vel)).symm
  have hb := Moments.integrate_bounds (u := v)
    (hm.comp hp.symm.measurable).aestronglyMeasurable
    (fun _ => hn _) hi (ae_of_all _ h)
  refine ⟨hp.integrable_comp_of_integrable hb.1,
    (hp.integral_comp' v).trans_le (hb.2.trans_eq ?_)⟩
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hU]

namespace Control

/-- Nonnegativity of the uniform energy bound. -/
theorem nonneg (h : Control C H) : 0 ≤ C := (h.slice 0).nonneg

/-- Joint measurability of the local density. -/
theorem density_meas (h : Control C H) : Measurable (density H) :=
  (h.meas.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

/-- The density is integrable on every time slice. -/
theorem density_slice (h : Control C H) (t : ℝ) :
    Integrable (fun x => density H (t,x)) ∧ (∫ x, density H (t,x)) ≤ C := by
  exact ⟨(h.slice t).int.integral_prod_left,
    (integral_prod _ (h.slice t).int).symm.trans_le (h.slice t).le⟩

/-- The density on any finite time interval. -/
theorem density_slab (h : Control C H) (hU : 0 ≤ U) :
    Integrable (density H) (slab U) ∧ (∫ z, density H z ∂slab U) ≤ U*C := by
  have hi : IntegrableOn (fun _ => C) (Icc 0 U) := continuousOn_const.integrableOn_Icc
  have hb := Moments.integrate_bounds h.density_meas.aestronglyMeasurable (density_nonneg H) hi
    (ae_of_all _ h.density_slice)
  refine ⟨hb.1,hb.2.trans_eq ?_⟩
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hU]

/-- The energy over a time interval has the corresponding integrated bound. -/
theorem energy (h : Control C H) (hU : 0 ≤ U) :
    SquareBound (full U) (field H) (U*C) := by
  have hb := full_integral hU (h.meas.pow_const 2) (fun _ => sq_nonneg _)
    (fun t => ⟨(h.slice t).int,(h.slice t).le⟩)
  exact ⟨h.meas,hb.1,hb.2⟩

/-- Measurability of the high fraction. -/
theorem fraction_meas (h : Control C H) (ε τ : ℝ) : Measurable (fraction ε τ H) :=
  measurable_const.min ((h.density_meas.const_mul _).div_const _)

/-- Integrability of the high component on the full slab. -/
theorem high_int (h : Control C H) (hτ : 0 < τ) (ε : ℝ) (hU : 0 ≤ U) :
    Integrable (high ε τ H) (full U) := by
  have hm : Measurable (high ε τ H) :=
    ((h.fraction_meas _ _).comp measurable_fst).mul (h.meas.pow_const _)
  refine (h.energy hU).int.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (high_nonneg hτ ..)]
  exact high_le hτ ..

/-- Integrability of the excess for a nonnegative measurable velocity envelope. -/
theorem excess_int (h : Control C H) (hU : 0 ≤ U) (hm : Measurable W)
    (hn : ∀ v, 0 ≤ W v) : Integrable (excess W H) (full U) := by
  have he : Measurable (excess W H) := measurable_const.max
    ((h.meas.pow_const _).sub ((h.density_meas.comp measurable_fst).mul (hm.comp measurable_snd)))
  refine (h.energy hU).int.mono' he.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (excess_nonneg ..)]
  exact max_le (sq_nonneg _) (sub_le_self _ (mul_nonneg (density_nonneg ..) (hn _)))

end Control
end BoltzmannBlowup.Fluid.LerayMicro
