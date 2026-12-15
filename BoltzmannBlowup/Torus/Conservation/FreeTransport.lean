module

public import BoltzmannBlowup.Torus.Construction.Lattice
public import BoltzmannBlowup.Conservation.Transport

/-!
# Free transport on the torus phase space

The phase-space integrals of §2.5. Integrals over `𝕋³ × ℝ³` are integrals
over `cell × ℝ³` of functions that are periodic in position. The unit cells
tile `ℝ³`, so a lattice sum over the cell unfolds to an integral over `ℝ³`
(as for the datum `eq:data` (1.2)), and the free shear `(x,v) ↦ (x + a v, v)`
preserves the phase integral of a periodic function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The unit cell is measurable. -/
theorem conservation_cell_measurable : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem conservation_tile_sum (z : Vel) :
    ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) = 1 := by
  have key : ∀ k : Lattice, z - lat k ∈ cell ↔ k = fun i => ⌊z i⌋ := by
    intro k
    simp only [cell, mem_ofPred_eq, mem_Ico, PiLp.sub_apply, lat_apply]
    constructor
    · intro h; funext i; rw [eq_comm, Int.floor_eq_iff]
      constructor <;> linarith [h i]
    · rintro rfl i
      exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
  rw [tsum_eq_single (fun i => ⌊z i⌋)]
  · simp [indicator, key]
  · intro k hk; simp [indicator, key, hk]

/-- The lattice embedding is odd. -/
private theorem conservation_lat_neg (k : Lattice) : lat (-k) = -lat k := by
  ext i; simp [lat_apply]

private theorem conservation_tsum_lat_neg (F : Vel → ℝ≥0∞) :
    ∑' k : Lattice, F (lat k) = ∑' k : Lattice, F (-lat k) := by
  rw [← (Equiv.neg Lattice).tsum_eq]
  simp [conservation_lat_neg]

/-- Unfolding: a lattice sum integrated over the unit cell is an integral over `ℝ³`. -/
private theorem conservation_lintegral_unfold {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in cell, ∑' k : Lattice, G (x - lat k) = ∫⁻ y, G y := by
  have hind : ∀ k : Lattice, Measurable fun y : Vel =>
      cell.indicator (fun _ => (1 : ℝ≥0∞)) (y - lat k) * G y := fun k =>
    ((measurable_const.indicator conservation_cell_measurable).comp (by fun_prop)).mul hG
  calc ∫⁻ x in cell, ∑' k : Lattice, G (x - lat k)
      = ∫⁻ x in cell, ∑' k : Lattice, G (x + lat k) := by
        refine lintegral_congr fun x => ?_
        rw [conservation_tsum_lat_neg (fun y => G (x + y))]
        simp [sub_eq_add_neg]
    _ = ∑' k : Lattice, ∫⁻ x in cell, G (x + lat k) :=
        lintegral_tsum fun k => (hG.comp (by fun_prop)).aemeasurable
    _ = ∑' k : Lattice, ∫⁻ y, cell.indicator (fun _ => (1 : ℝ≥0∞)) (y - lat k) * G y := by
        congr 1; funext k
        rw [← lintegral_add_right_eq_self (μ := (volume : Measure Vel)) _ (lat k),
          ← lintegral_indicator conservation_cell_measurable]
        refine lintegral_congr fun x => ?_
        simp only [add_sub_cancel_right, indicator]
        split_ifs <;> simp_all
    _ = ∫⁻ y, ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (y - lat k) * G y :=
        (lintegral_tsum fun k => (hind k).aemeasurable).symm
    _ = ∫⁻ y, G y := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.tsum_mul_right, conservation_tile_sum, one_mul]

/-- Translation invariance of the cell integral of a periodic function. -/
theorem conservation_lintegral_cell_add {g : Vel → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ x (k : Lattice), g (x + lat k) = g x) (b : Vel) :
    ∫⁻ x in cell, g (x + b) = ∫⁻ x in cell, g x := by
  have hp' : ∀ x (k : Lattice), g (x - lat k) = g x := fun x k => by
    have := hp (x - lat k) k; rw [sub_add_cancel] at this; exact this.symm
  let F : Vel → ℝ≥0∞ := fun y => cell.indicator (fun _ => (1 : ℝ≥0∞)) (y - b) * g y
  have hF : Measurable F :=
    ((measurable_const.indicator conservation_cell_measurable).comp (by fun_prop)).mul hg
  calc ∫⁻ x in cell, g (x + b) = ∫⁻ x, F (x + b) := by
        rw [← lintegral_indicator conservation_cell_measurable]
        refine lintegral_congr fun x => ?_
        simp only [F, add_sub_cancel_right, indicator]
        split_ifs <;> simp_all
    _ = ∫⁻ y, F y := lintegral_add_right_eq_self F b
    _ = ∫⁻ x in cell, ∑' k : Lattice, F (x - lat k) := (conservation_lintegral_unfold hF).symm
    _ = ∫⁻ x in cell, g x := by
        refine lintegral_congr fun x => ?_
        simp only [F, hp', ENNReal.tsum_mul_right]
        rw [show (fun k : Lattice => cell.indicator (fun _ => (1 : ℝ≥0∞)) (x - lat k - b)) =
            fun k => cell.indicator (fun _ => (1 : ℝ≥0∞)) (x - b - lat k) from
          funext fun k => by rw [sub_right_comm], conservation_tile_sum, one_mul]

/-- The free shear preserves the phase integral of a function periodic in position. -/
theorem conservation_lintegral_phase_shear {F : Vel × Vel → ℝ≥0∞} (hF : Measurable F)
    (hp : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (a : ℝ) :
    ∫⁻ z, F (z.1 + a • z.2, z.2) ∂phase = ∫⁻ z, F z ∂phase := by
  rw [lintegral_prod_symm' (fun z : Vel × Vel => F (z.1 + a • z.2, z.2)) (hF.comp (by fun_prop)),
    lintegral_prod_symm' _ hF]
  refine lintegral_congr fun v => ?_
  exact conservation_lintegral_cell_add (g := fun x => F (x, v))
    (hF.comp (show Measurable (fun x : Vel => (x, v)) by fun_prop)) (fun x k => hp x v k) (a • v)

/-- Unfolding in phase space: a lattice sum integrated over `cell × ℝ³` is
an integral over `ℝ³ × ℝ³`. -/
theorem conservation_lintegral_phase_unfold {G : Vel × Vel → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, ∑' k : Lattice, G (z.1 - lat k, z.2) ∂phase = ∫⁻ z, G z ∂(volume.prod volume) := by
  rw [lintegral_prod_symm' (fun z : Vel × Vel => ∑' k : Lattice, G (z.1 - lat k, z.2))
      (Measurable.tsum fun k => hG.comp (by fun_prop)),
    lintegral_prod_symm' _ hG]
  refine lintegral_congr fun v => ?_
  exact conservation_lintegral_unfold (G := fun x => G (x, v))
    (hG.comp (show Measurable (fun x : Vel => (x, v)) by fun_prop))

/-- The free shear preserves integrability of a function periodic in position. -/
theorem conservation_integrable_phase_shear_iff {F : Vel × Vel → ℝ} (hF : Measurable F)
    (hp : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (a : ℝ) :
    Integrable (fun z : Vel × Vel => F (z.1 + a • z.2, z.2)) phase ↔ Integrable F phase := by
  have hm : Measurable (fun z : Vel × Vel => F (z.1 + a • z.2, z.2)) := hF.comp (by fun_prop)
  have he := conservation_lintegral_phase_shear (F := fun z => ‖F z‖ₑ) hF.eNorm
    (fun x v k => by simp only [hp]) a
  constructor
  · intro h
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖F z‖ₑ ∂phase < ⊤
    rw [← he]; exact h.2
  · intro h
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖F (z.1 + a • z.2, z.2)‖ₑ ∂phase < ⊤
    rw [he]; exact h.2

/-- The free shear preserves the phase integral of a function periodic in position. -/
theorem conservation_integral_phase_shear {F : Vel × Vel → ℝ} (hF : Measurable F)
    (hp : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (a : ℝ) :
    ∫ z, F (z.1 + a • z.2, z.2) ∂phase = ∫ z, F z ∂phase := by
  by_cases hi : Integrable F phase
  · have hi' := (conservation_integrable_phase_shear_iff hF hp a).mpr hi
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi',
      conservation_lintegral_phase_shear (F := fun z => ENNReal.ofReal (F z)) hF.ennreal_ofReal
        (fun x v k => by simp only [hp]) a,
      conservation_lintegral_phase_shear (F := fun z => ENNReal.ofReal (-F z)) hF.neg.ennreal_ofReal
        (fun x v k => by simp only [hp]) a]
  · rw [integral_undef hi, integral_undef (fun h => hi ((conservation_integrable_phase_shear_iff hF hp a).mp h))]

end BoltzmannBlowup.Torus
