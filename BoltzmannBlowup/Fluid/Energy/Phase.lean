module

public import BoltzmannBlowup.Fluid.Energy.Absorption

/-!
# Integration in space of the velocity estimates

For `sec:regular`, `collision` and `linear` apply the fluctuation
operators separately over each spatial point. Fubini transports the
velocity L² bound to phase space in `collision_square`. The linear
operator permits a constant Maxwellian factor in the first argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

/-- Product Lebesgue measure in position and velocity. -/
abbrev phaseVolume : Measure Phase := volume.prod volume

/-- A velocity slice at one position. -/
def atX (f : Phase → ℝ) (x : Vel) : Vel → ℝ := fun v => f (x, v)

/-- Squared velocity norm, as a function of position. -/
def sliceEnergy (f : Phase → ℝ) (x : Vel) : ℝ := ∫ v, atX f x v ^ 2

/-- Spatially local collision contribution. -/
def collision (f g : Phase → ℝ) (z : Phase) : ℝ := Γ (atX f z.1) (atX g z.1) z.2

/-- The linearised term, prior to multiplication by the factor two. -/
def linear (e : Phase → ℝ) : Phase → ℝ := collision (fun z => sqrtM z.2) e

variable {e f g : Phase → ℝ} {A B : ℝ}

/-- Joint measurability of the collision term. -/
theorem measurable_collision (hf : Measurable f) (hg : Measurable g) :
    Measurable (collision f g) := by
  have h : Measurable (fun p : Phase × CollisionSpace =>
      gammaTerm (atX f p.1.1) (atX g p.1.1) p.1.2 p.2) := by
    have hm := continuous_sqrtM.measurable
    unfold gammaTerm QplusTerm atX postV postW
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- An L² bound in phase gives L² slices almost everywhere. -/
theorem SquareBound.atX_ae (hf : SquareBound phaseVolume f A) :
    ∀ᵐ x, SquareBound volume (atX f x) (sliceEnergy f x) := by
  filter_upwards [hf.int.prod_right_ae] with x hx
  exact ⟨hf.meas.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop), hx, le_rfl⟩

/-- Integrability of the squared velocity norms. -/
theorem SquareBound.slice_int (hf : SquareBound phaseVolume f A) :
    Integrable (sliceEnergy f) := hf.int.integral_prod_left

/-- The integral of the velocity norms gives the phase energy. -/
theorem SquareBound.slice_le (hf : SquareBound phaseVolume f A) :
    (∫ x, sliceEnergy f x) ≤ A :=
  (integral_prod _ hf.int).symm.trans_le hf.le

/-- Recover the joint L² bound from a majorant for almost every velocity slice. -/
theorem square_of_slices {a : Vel → ℝ} (hm : Measurable f) (hi : Integrable a)
    (hf : ∀ᵐ x, SquareBound volume (atX f x) (a x)) (hA : (∫ x, a x) ≤ A) :
    SquareBound phaseVolume f A := by
  have hs : Integrable (sliceEnergy f) := by
    refine hi.mono' ((hm.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Vel))).aestronglyMeasurable ?_
    filter_upwards [hf] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ sliceEnergy f x from
      integral_nonneg fun _ => sq_nonneg _)]
    exact hx.le
  have hj : Integrable (fun z => f z ^ 2) phaseVolume := by
    refine (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
      ⟨hf.mono fun _ hx => hx.int, ?_⟩
    simp only [Real.norm_eq_abs, abs_sq]
    exact hs
  refine ⟨hm, hj, (integral_prod _ hj).trans_le ?_⟩
  exact (integral_mono_ae hs hi (hf.mono fun _ hx => hx.le)).trans hA

/-- A measurable collision source is in L² if the product of the two
squared velocity norms has an integrable majorant. -/
theorem collision_square {a b : Vel → ℝ}
    (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ᵐ x, SquareBound volume (atX f x) (a x))
    (hg : ∀ᵐ x, SquareBound volume (atX g x) (b x))
    (hi : Integrable (fun x => a x * b x)) (hb : (∫ x, a x * b x) ≤ B) :
    SquareBound phaseVolume (collision f g) (4 * B) := by
  refine square_of_slices (measurable_collision hm hn) (hi.const_mul 4) ?_ ?_
  · filter_upwards [hf, hg] with x hfx hgx
    exact hfx.gamma hgx
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- The linearised term acts boundedly on the full phase L² space. -/
theorem SquareBound.linear (he : SquareBound phaseVolume e A) :
    SquareBound phaseVolume (Energy.linear e) (4 * A) := by
  refine collision_square (a := fun _ => 1) (continuous_sqrtM.measurable.comp measurable_snd)
    he.meas (ae_of_all _ fun _ => unit_sqrtM) he.atX_ae ?_ ?_
  · simpa only [one_mul] using he.slice_int
  · simpa only [one_mul] using he.slice_le

end BoltzmannBlowup.Fluid.Energy
