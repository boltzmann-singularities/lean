module

public import BoltzmannBlowup.Torus.Construction.Lattice
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Free transport preserves `𝕋³ × ℝ³`

Used for the entropy and conservation arguments of §2.5. For a function
periodic in position, the phase-space integral over `cell × ℝ³` is invariant
under the free-transport shear `(x, v) ↦ (x + s v, v)` of `eq:boltz` (1.1).
The unit cell is a fundamental domain of `ℤ³` (`ZSpan.isAddFundamentalDomain`),
and so is each of its translates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The standard basis of `ℝ³`. -/
private abbrev entropy_basis : Module.Basis (Fin 3) ℝ Vel := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The integer span of the standard basis. -/
private abbrev entropy_L : Submodule ℤ Vel := Submodule.span ℤ (Set.range entropy_basis)

private instance entropy_L_countable : Countable entropy_L.toAddSubgroup :=
  inferInstanceAs (Countable entropy_L)

private theorem entropy_cell_eq : cell = ZSpan.fundamentalDomain entropy_basis := by
  ext x
  simp [cell, ZSpan.fundamentalDomain]

private theorem entropy_L_lat {g : Vel} (hg : g ∈ entropy_L) : ∃ k : Lattice, g = lat k := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    rw [lat_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, EuclideanSpace.basisFun_apply]
  | zero => exact ⟨0, by ext j; simp [lat_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
    exact ⟨k + j, (lat_add k j).symm⟩
  | smul n x _ hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨n • k, by ext j; simp [lat_apply]⟩

private theorem entropy_cell_fd : IsAddFundamentalDomain entropy_L.toAddSubgroup cell volume := by
  rw [entropy_cell_eq]
  exact ZSpan.isAddFundamentalDomain' entropy_basis volume

private theorem entropy_cell_shift_fd (a : Vel) :
    IsAddFundamentalDomain entropy_L.toAddSubgroup ((fun x => x - a) ⁻¹' cell) volume :=
  entropy_cell_fd.preimage_of_equiv (measurePreserving_sub_right volume a).quasiMeasurePreserving
    (e := id) Function.bijective_id (fun g x => by
      simp only [id, AddSubgroup.vadd_def, vadd_eq_add]
      abel)

private theorem entropy_preimage_shift (a : Vel) :
    (fun x => x + a) ⁻¹' ((fun x => x - a) ⁻¹' cell) = cell := by
  ext x; simp

/-- Translation invariance of cell integrals of periodic functions. -/
theorem entropy_cell_lintegral_add {G : Vel → ℝ≥0∞} (hper : ∀ x (k : Lattice), G (x + lat k) = G x)
    (a : Vel) : ∫⁻ x in cell, G (x + a) = ∫⁻ x in cell, G x := by
  have h := (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight a) G ((fun x => x - a) ⁻¹' cell)
  rw [entropy_preimage_shift] at h
  rw [h]
  refine (entropy_cell_shift_fd a).setLIntegral_eq entropy_cell_fd G fun g x => ?_
  obtain ⟨k, hk⟩ := entropy_L_lat (Submodule.mem_toAddSubgroup _ |>.mp g.2)
  rw [AddSubgroup.vadd_def, vadd_eq_add, hk, add_comm, hper]

/-- Translation invariance of cell integrals of periodic functions. -/
theorem entropy_cell_integral_add {G : Vel → ℝ} (hper : ∀ x (k : Lattice), G (x + lat k) = G x)
    (a : Vel) : ∫ x in cell, G (x + a) = ∫ x in cell, G x := by
  have h := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (measurableEmbedding_addRight a) G ((fun x => x - a) ⁻¹' cell)
  rw [entropy_preimage_shift] at h
  rw [h]
  refine (entropy_cell_shift_fd a).setIntegral_eq entropy_cell_fd fun g x => ?_
  obtain ⟨k, hk⟩ := entropy_L_lat (Submodule.mem_toAddSubgroup _ |>.mp g.2)
  rw [AddSubgroup.vadd_def, vadd_eq_add, hk, add_comm, hper]

/-- Free transport preserves phase-space integrals of periodic functions. -/
theorem entropy_shear_lintegral (s : ℝ) {g : Vel × Vel → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ x v (k : Lattice), g (x + lat k, v) = g (x, v)) :
    ∫⁻ z, g (z.1 + s • z.2, z.2) ∂phase = ∫⁻ z, g z ∂phase := by
  rw [lintegral_prod_symm (fun z : Vel × Vel => g (z.1 + s • z.2, z.2))
    (hg.comp (by fun_prop)).aemeasurable, lintegral_prod_symm g hg.aemeasurable]
  refine lintegral_congr fun v => ?_
  exact entropy_cell_lintegral_add (G := fun x => g (x, v)) (fun x k => hper x v k) (s • v)

/-- Free transport preserves phase-space integrability of periodic functions. -/
theorem entropy_shear_integrable (s : ℝ) {g : Vel × Vel → ℝ} (hg : Measurable g)
    (hper : ∀ x v (k : Lattice), g (x + lat k, v) = g (x, v)) :
    Integrable (fun z => g (z.1 + s • z.2, z.2)) phase ↔ Integrable g phase := by
  have hl := entropy_shear_lintegral s (g := fun z => ‖g z‖ₑ) hg.eNorm (fun x v k => by
    simp only [hper])
  constructor
  · intro h
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [← hl]
    exact h.2
  · intro h
    refine ⟨(hg.comp (by fun_prop)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [hl]
    exact h.2

/-- Free transport preserves phase-space integrals of periodic functions. -/
theorem entropy_shear_integral (s : ℝ) {g : Vel × Vel → ℝ} (hg : Measurable g)
    (hper : ∀ x v (k : Lattice), g (x + lat k, v) = g (x, v)) :
    ∫ z, g (z.1 + s • z.2, z.2) ∂phase = ∫ z, g z ∂phase := by
  by_cases hi : Integrable g phase
  · have hi' := (entropy_shear_integrable s hg hper).mpr hi
    rw [integral_prod_symm _ hi', integral_prod_symm _ hi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    exact entropy_cell_integral_add (G := fun x => g (x, v)) (fun x k => hper x v k) (s • v)
  · have hi' : ¬ Integrable (fun z => g (z.1 + s • z.2, z.2)) phase :=
      fun h => hi ((entropy_shear_integrable s hg hper).mp h)
    rw [integral_undef hi, integral_undef hi']

end BoltzmannBlowup.Torus
