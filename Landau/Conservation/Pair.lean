module

public import Landau.Conservation.Decay
public import Landau.Data.Shear
public import Landau.Diffusion.Change
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Absolute integrability on pairs of velocities

Section 4.1, Fubini in (1.1) (`eq:Landau`). We bound the Coulomb
singularity on the unit ball in relative velocity using boundedness of
one factor. Outside that ball each factor is integrated in its own
variable. This gives a single majorant for passing to the limit in the
regularised diffusion term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric

namespace Landau.Conservation

/-- Product of two velocity functions coupled by a relative velocity kernel. -/
def pairWeight (k f g : Vel → ℝ) (z : Vel × Vel) : ℝ := k (z.1 - z.2) * f z.1 * g z.2

variable {k f g : Vel → ℝ}

/-- Measurability of the paired expression. -/
theorem measurable_pairWeight (hk : Measurable k) (hf : Measurable f) (hg : Measurable g) :
    Measurable (pairWeight k f g) :=
  ((hk.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_fst)).mul
    (hg.comp measurable_snd)

/-- An integrable product with a bounded interaction. -/
theorem integrable_pairWeight (hk : BoundedCoefficient k) (hf : Decays f) (hg : Decays g) :
    Integrable (pairWeight k f g) (volume.prod volume) := by
  obtain ⟨C, _, hC⟩ := hk.bound
  unfold pairWeight
  simp only [mul_assoc]
  exact (hf.integrable.mul_prod hg.integrable).bdd_mul (c := C)
    (hk.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (.of_forall fun _ => hC _)

private def near (u : Vel) : ℝ :=
  (ball (0 : Vel) 1).indicator (fun v => ‖v‖⁻¹) u

private theorem integrable_near : Integrable near := by
  have h : IntegrableOn (fun u : Vel => ‖u‖⁻¹) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by norm_num [Vel])
      (by norm_num [Vel]) (.of_forall fun z => ?_) measurable_norm.inv.aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
      Real.rpow_one]
  exact h.integrable_indicator measurableSet_ball

private theorem inv_norm_le (u : Vel) : ‖u‖⁻¹ ≤ near u + 1 := by
  by_cases h : ‖u‖ < 1
  · have hu : u ∈ ball (0 : Vel) 1 := by simpa using h
    rw [near, Set.indicator_of_mem hu]
    exact le_add_of_nonneg_right zero_le_one
  have hu : u ∉ ball (0 : Vel) 1 := by simpa using h
  rw [near, Set.indicator_of_notMem hu, zero_add]
  exact inv_le_one_of_one_le₀ (le_of_not_gt h)

/-- Every decaying distribution gives a well-defined collision matrix at
every velocity, including the diagonal singularity. -/
theorem Decays.finiteCollision (hf : Decays f) (v : Vel) : FiniteCollision f v := by
  obtain ⟨C, _, hC⟩ := hf.bounded.bound
  apply (finiteCollision_iff hf.continuous.measurable).mpr
  have hi := (integrable_near.comp_sub_left v).mul_bdd (g := fun u => |f u|) (c := C)
    hf.continuous.abs.aestronglyMeasurable (.of_forall fun u => by simpa using hC u)
  refine (hi.add hf.integrable.abs).mono'
    (((measurable_const.sub measurable_id).norm.inv.mul hf.continuous.measurable).aestronglyMeasurable)
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - u‖⁻¹)]
  simpa only [add_mul, one_mul, Pi.add_apply] using
    mul_le_mul_of_nonneg_right (inv_norm_le (v - u)) (abs_nonneg (f u))

/-- Absolute majorant for pairings with the Coulomb kernel. -/
def pairMajorant (f g : Vel → ℝ) (z : Vel × Vel) : ℝ :=
  ‖z.1 - z.2‖⁻¹ * |f z.1| * |g z.2|

/-- The local singularity leaves this majorant integrable on the product
of the two velocity spaces. -/
theorem integrable_pairMajorant (hf : Decays f) (hg : Decays g) :
    Integrable (pairMajorant f g) (volume.prod volume) := by
  obtain ⟨C, _, hC⟩ := hf.bounded.bound
  have hi : Integrable (fun z : Vel × Vel => near (z.1 - z.2) * |g z.2|) (volume.prod volume) := by
    simpa only [Function.comp_def, neg_smul, one_smul, ← sub_eq_add_neg] using
      (measurePreserving_flight_shear (-1)).integrable_comp_of_integrable
        (integrable_near.mul_prod hg.integrable.abs)
  have hj := hi.mul_bdd (g := fun z => |f z.1|) (c := C)
    (hf.continuous.abs.comp continuous_fst).aestronglyMeasurable
    (.of_forall fun z => by simpa using hC z.1)
  have hm : Measurable (pairMajorant f g) :=
    measurable_pairWeight measurable_norm.inv hf.continuous.abs.measurable
      hg.continuous.abs.measurable
  refine (hj.add (hf.integrable.abs.mul_prod hg.integrable.abs)).mono' hm.aestronglyMeasurable
    (.of_forall fun z => ?_)
  dsimp only [pairMajorant, Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (inv_norm_le (z.1 - z.2)) (abs_nonneg (f z.1)))
    (abs_nonneg (g z.2))).trans_eq ?_
  ring

/-- Pointwise domination of every paired kernel obeying the Coulomb bound. -/
theorem norm_pairWeight_le (hk : ∀ u, |k u| ≤ ‖u‖⁻¹) (f g : Vel → ℝ) (z : Vel × Vel) :
    ‖pairWeight k f g z‖ ≤ pairMajorant f g z := by
  simp only [pairWeight, pairMajorant, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk _) (abs_nonneg _))
    (abs_nonneg _)

end Landau.Conservation
