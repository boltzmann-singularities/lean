module

public import Landau.Conservation.Distribution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Classical differentiation of the Coulomb convolution

Section 1.1, equivalence of the two forms of (1.1) (`eq:Landau`).
Writing the collision matrix in relative velocity transfers derivatives
to the profile. A fixed multiple of Φ dominates the translated field in
a unit neighbourhood. The Coulomb singularity is then harmless in the
dominated differentiation theorem.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau.Conservation

/-- A bounded shift loses only a constant in the localisation. -/
theorem Phi_shift_le {a : Vel} (ha : ‖a‖ ≤ 1) (y : Vel) :
    Phi (y + a) ≤ 3 ^ 5 * Phi y := by
  have he : ‖y‖ ≤ ‖y + a‖ + 1 := by
    simpa only [add_sub_cancel_right] using
      (norm_sub_le (y + a) a).trans (add_le_add_right ha _)
  have hi : 1 + ‖y‖ ^ 2 ≤ 3 * (1 + ‖y + a‖ ^ 2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg y) he 2, sq_nonneg (‖y + a‖ - 1)]
  rw [Phi, Phi, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hi _

private theorem decay_Phi : Decays Phi :=
  ⟨continuous_Phi, 1, zero_le_one, fun v => by rw [abs_of_pos (Phi_pos v), one_mul]⟩

namespace Field

variable {f : Vel → ℝ} {df : Fin 3 → Vel → ℝ} (hf : Field f df)
include hf

/-- Values of a directional derivative on the entire line. -/
theorem deriv_line (v : Vel) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (v + r • basisVec i)) (df i (v + t • basisVec i)) t := by
  have he : HasDerivAt (fun r : ℝ => f ((v + t • basisVec i) + r • basisVec i))
      (df i (v + t • basisVec i)) (t - t) := by
    rw [sub_self]
    exact hf.partial_eq _ _
  simpa only [Function.comp_def, add_assoc, ← add_smul, add_sub_cancel, mul_one] using
    he.comp (h := fun r => r - t) t ((hasDerivAt_id' t).sub_const t)

/-- Differentiate the true matrix entry by inserting the corresponding
derivative of the profile into its convolution. -/
theorem hasPartial_matrix (v : Vel) (i j k : Fin 3) :
    HasPartial i v (fun w => collisionMatrix f w j k) (collisionMatrix (df i) v j k) := by
  let F := fun (t : ℝ) (u : Vel) => K u j k * f (v + t • basisVec i - u)
  let G := fun (t : ℝ) (u : Vel) => K u j k * df i (v + t • basisVec i - u)
  have hF (t : ℝ) : Integrable (F t) :=
    (hf.value.finiteCollision (v + t • basisVec i)).entries j k
  have hG (t : ℝ) : Integrable (G t) :=
    ((hf.grad i).finiteCollision (v + t • basisVec i)).entries j k
  obtain ⟨C, hC, hb⟩ := (hf.grad i).bound
  let bound := fun u => (C * 3 ^ 5) * ‖K u j k * Phi (v - u)‖
  have hi : Integrable bound :=
    ((decay_Phi.finiteCollision v).entries j k).norm.const_mul _
  have hbound (u : Vel) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      ‖G t u‖ ≤ bound u := by
    have he : ‖t • basisVec i‖ ≤ 1 := by
      simpa only [norm_smul, norm_basisVec, mul_one, dist_zero_right] using
        (Metric.mem_ball.mp ht).le
    dsimp only [G, bound]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Phi_pos _),
      add_sub_right_comm]
    refine (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Phi_shift_le he (v - u)) hC) (abs_nonneg _)).trans_eq ?_
    ring
  have hd (u : Vel) (t : ℝ) : HasDerivAt (fun r => F r u) (G t u) t := by
    simp only [F, G, add_sub_right_comm v _ u]
    exact (hf.deriv_line (v - u) i t).const_mul _
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.ball_mem_nhds 0 zero_lt_one) (.of_forall fun t => (hF t).aestronglyMeasurable)
    (hF 0) (hG 0).aestronglyMeasurable (.of_forall hbound) hi
    (.of_forall fun u t _ => hd u t)).2
  unfold HasPartial
  simp only [collisionMatrix_eq_average, average, Matrix.of_apply]
  simpa only [F, G, zero_smul, add_zero] using ht

end Field
end Landau.Conservation
