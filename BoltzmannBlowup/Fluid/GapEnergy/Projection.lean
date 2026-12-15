module

public import BoltzmannBlowup.Fluid.GapEnergy.Phase
public import BoltzmannBlowup.Fluid.Energy.Product
public import BoltzmannBlowup.Fluid.HeatExpansion.Residual

/-!
# Spatial derivatives of the macroscopic projection

In §2.2 (`sec:regular`), projection commutes with spatial derivatives.
Integrability of each Gaussian mode and the bounded strip derivatives
justify differentiation under the velocity integral. Thus the projection
of every differentiated collision vanishes exactly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

variable {S t : ℝ} {p q : Series} {i : Fin 3} {l : List (Fin 3)}

/-- Each mode has finite first absolute integral as well as finite energy. -/
theorem basis_integrable (j : Fin 5) : Integrable (Spectral.basis j) := by
  obtain ⟨F,hF⟩ := Expansion.weighted_schwartz (Spectral.CollisionMode.basic j).growth
  refine F.integrable.congr (ae_of_all _ fun v => ?_)
  rw [hF,Expansion.weighted,Spectral.basis_eq,mul_comm]

private theorem coefficient_integrable (h : Strip S p) (ht : t ∈ Icc 0 S)
    (x : Vel) (j : Fin 5) :
    Integrable (fun w => Spectral.basis j w * p t (x,w)) := by
  obtain ⟨K,_,hb⟩ := h.bound
  refine ((basis_integrable j).norm.mul_const K).mono'
    ((Spectral.basis_continuous j).mul (h.velocity ht x)).aestronglyMeasurable ?_
  refine ae_of_all _ fun w => ?_
  rw [norm_mul,Real.norm_eq_abs (p t _)]
  exact mul_le_mul_of_nonneg_left (hb t ht _) (norm_nonneg _)

private theorem coefficient_deriv (h : Step S i p q) (ht : t ∈ Icc 0 S)
    (x : Vel) (j : Fin 5) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ w, Spectral.basis j w * p t (x + r • axis i,w))
      (∫ w, Spectral.basis j w * q t (x + s • axis i,w)) s := by
  obtain ⟨K,_,hb⟩ := h.tgt.bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r w => Spectral.basis j w * p t (x + r • axis i,w))
    (F' := fun r w => Spectral.basis j w * q t (x + r • axis i,w)) univ_mem
    (Eventually.of_forall fun _ => (coefficient_integrable h.src ht _ j).aestronglyMeasurable)
    (coefficient_integrable h.src ht _ j)
    (coefficient_integrable h.tgt ht _ j).aestronglyMeasurable ?_
    ((basis_integrable j).norm.mul_const K) ?_).2
  · refine ae_of_all _ fun w r _ => ?_
    rw [norm_mul,Real.norm_eq_abs (q t _)]
    exact mul_le_mul_of_nonneg_left (hb t ht _) (norm_nonneg _)
  · exact ae_of_all _ fun w r _ => (h.deriv t ht x w r).const_mul _

/-- Every differentiated collision coefficient can be paired with the
same Gaussian modes after differentiation. -/
theorem project_deriv (h : Step S i p q) (ht : t ∈ Icc 0 S)
    (x v : Vel) (s : ℝ) :
    HasDerivAt (fun r : ℝ => project (p t) (x + r • axis i,v))
      (project (q t) (x + s • axis i,v)) s := by
  unfold project Spectral.P
  exact HasDerivAt.fun_sum fun j _ =>
    (coefficient_deriv h ht x j s).mul_const (Spectral.basis j v)

/-- If the macroscopic projection of a source is zero everywhere, it is
also zero after any chain of bounded spatial derivatives. -/
theorem projection_zero (h : Chain S l p q) (ht : t ∈ Icc 0 S)
    (hp : ∀ x, Spectral.P (atX (p t) x) = 0) :
    ∀ x, Spectral.P (atX (q t) x) = 0 := by
  induction l generalizing q with
  | nil => exact h.1.symm ▸ hp
  | cons i l ih =>
    obtain ⟨r,hr,hd⟩ := h
    have hz := ih hr
    intro x
    funext v
    have hh := project_deriv hd ht x v 0
    simp only [zero_smul,add_zero] at hh
    have he : (fun s : ℝ => project (r t) (x+s • axis i,v)) = fun _ => (0:ℝ) :=
      funext fun _ => congrFun (hz _) v
    rw [he] at hh
    exact hh.unique (hasDerivAt_const _ _)

/-- Orthogonality of any derived collision term, for each position.
The two factors need no explicit decay beyond the regularity assumptions. -/
theorem collision_zero {f g : Gas} {A B : ℝ}
    (hf : Controlled S f A) (hg : Controlled S g B) (ht : t ∈ Icc 0 S)
    (h : Chain S l (fun u => collision (jet [] f u) (jet [] g u)) q) :
    ∀ x, Spectral.P (atX (q t) x) = 0 := by
  refine projection_zero h ht fun x => ?_
  have hl : ([] : List (Fin 3)).length ≤ 6 := by simp
  have hb := Thermal.Profile.gamma_basis (hf.square_slice hl ht x) (hg.square_slice hl ht x)
  funext v
  simp only [Spectral.P,Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  change (∫ w, Spectral.basis j w * Regular.Γ (atX (jet [] f t) x) (atX (jet [] g t) x) w) * _ = _
  simp_rw [mul_comm (Spectral.basis j _) (Regular.Γ _ _ _),(hb j).integral,zero_mul]

end BoltzmannBlowup.Fluid.GapEnergy
