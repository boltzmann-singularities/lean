module

public import Landau.Diffusion.Average
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Absolute convergence and change of velocity variable

For (1.1) (`eq:Landau`), the substitution u = v − w is an involution
preserving Lebesgue measure. The entries of the matrix are integrable
precisely when the scalar potential is absolutely convergent for a
measurable density. This also proves the factor of two in the trace used
in §4.3. The final formulas convert the matrix to the moving coordinates
of (2.1) (`eq:g`).
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace Landau

variable {h : Vel → ℝ} {v : Vel}

/-- Writing the convolution in relative velocities. -/
theorem collisionMatrix_eq_average (h : Vel → ℝ) (v : Vel) :
    collisionMatrix h v = average (fun u => h (v - u)) := by
  ext i j
  simp only [collisionMatrix, average, Matrix.of_apply]
  rw [← integral_sub_left_eq_self (fun w => K (v - w) i j * h w) volume v]
  simp only [sub_sub_cancel]

/-- Absolute convergence transports through u = v − w. -/
theorem FiniteCollision.entries (hi : FiniteCollision h v) (i j : Fin 3) :
    Integrable (fun u => K u i j * h (v - u)) := by
  simpa only [sub_sub_cancel] using (hi i j).comp_sub_left v

/-- Absolute convergence can also be tested entirely in relative velocities. -/
theorem finiteCollision_of_entries
    (he : ∀ i j, Integrable (fun u => K u i j * h (v - u))) : FiniteCollision h v := by
  intro i j
  simpa only [sub_sub_cancel] using (he i j).comp_sub_left v

/-- The scalar potential is finite as soon as the diagonal integrals exist. -/
theorem FiniteCollision.potential (hi : FiniteCollision h v) :
    Integrable (fun w => ‖v - w‖⁻¹ * h w) := by
  have ht : Integrable (fun w => (K (v - w)).trace * h w) := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hi i i
  refine (ht.const_mul (1 / 2 : ℝ)).congr (.of_forall fun w => ?_)
  simp only [trace_K]
  ring

/-- Equivalence between entrywise integrability and integrability of the scalar
Coulomb potential. -/
theorem finiteCollision_iff (hm : Measurable h) :
    FiniteCollision h v ↔ Integrable (fun w => ‖v - w‖⁻¹ * h w) := by
  refine ⟨FiniteCollision.potential, fun he => ?_⟩
  have hh : HasPotential (fun u => h (v - u)) := by
    simpa only [HasPotential, sub_sub_cancel] using he.comp_sub_left v
  exact finiteCollision_of_entries (hh.entry (hm.comp (measurable_const.sub measurable_id)))

/-- Trace of the diffusion matrix in physical coordinates. -/
theorem trace_collisionMatrix (hi : FiniteCollision h v) :
    (collisionMatrix h v).trace = 2 * ∫ w, ‖v - w‖⁻¹ * h w := by
  calc
    _ = ∫ w, (K (v - w)).trace * h w := by
      simp only [collisionMatrix, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => hi i i]
    _ = _ := by simp only [trace_K, mul_assoc, integral_const_mul]

/-- Positivity of the matrix for nonnegative velocity slices. -/
theorem collisionMatrix_posSemidef (hi : FiniteCollision h v) (hn : 0 ≤ h) :
    (collisionMatrix h v).PosSemidef := by
  rw [collisionMatrix_eq_average]
  refine posSemidef_of_form (average_isHermitian _) fun x => ?_
  rw [form_average_of_entries hi.entries]
  exact integral_nonneg fun u => mul_nonneg (form_K_nonneg u x) (hn _)

/-- Upper bound for each entry by the scalar potential. -/
theorem abs_collisionMatrix_le (hi : FiniteCollision h v) (hn : 0 ≤ h) (i j : Fin 3) :
    |collisionMatrix h v i j| ≤ ∫ w, ‖v - w‖⁻¹ * h w := by
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi i j).abs hi.potential ?_)
  intro w
  simp only [abs_mul, abs_of_nonneg (hn w)]
  exact mul_le_mul_of_nonneg_right (abs_K_le_inv _ i j) (hn w)

/-- For admissible nonnegative densities, every entry has size at most half the trace. -/
theorem abs_collisionMatrix_le_half_trace (hi : FiniteCollision h v) (hn : 0 ≤ h)
    (i j : Fin 3) : |collisionMatrix h v i j| ≤ (collisionMatrix h v).trace / 2 := by
  rw [trace_collisionMatrix hi, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact abs_collisionMatrix_le hi hn i j

/-- The derivative along free transport leaves the moving spatial coordinate fixed. -/
theorem physical_along (ε : ℝ) (g : ℝ → Phase → ℝ) (x v : Vel) (t : ℝ) :
    physical ε g t (x + t • v) v = ε * g t (x + v, v) := by
  simp only [physical, add_assoc, ← add_smul, add_sub_cancel, one_smul]

/-- Transformation of A[f] into the matrix in (2.1). -/
theorem physical_collisionMatrix (ε : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (x v : Vel) :
    collisionMatrix (physical ε g t x) v =
      ε • diffusion (1 - t) (g t) (x + (1 - t) • v, v) := by
  rw [collisionMatrix_eq_average]
  ext i j
  simp only [average, physical, diffusion, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, smul_sub, add_sub_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  exact mul_left_comm _ _ _

/-- The same substitution verifies the integrability required in the equation. -/
theorem physical_finiteCollision {ε t : ℝ} {g : ℝ → Phase → ℝ} {x v : Vel}
    (hi : HasPotential (g t ∘ shift (1 - t) (x + (1 - t) • v, v)))
    (hm : Measurable (g t)) : FiniteCollision (physical ε g t x) v := by
  refine finiteCollision_of_entries fun i j => ?_
  have he := (hi.entry (hm.comp (continuous_shift _ _).measurable) i j).const_mul ε
  refine he.congr (.of_forall fun u => ?_)
  simp only [Function.comp_apply, shift, physical, smul_sub, add_sub_assoc]
  exact mul_left_comm _ _ _

end Landau
