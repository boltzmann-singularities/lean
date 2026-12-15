module

public import BoltzmannBlowup.Fluid.Energy.Product
public import BoltzmannBlowup.Fluid.Energy.Transport
public import BoltzmannBlowup.Fluid.Energy.Restrictions

/-!
# The equation for the difference of fluctuations

In §2, `sec:regular`, write the exact fluctuation as the comparison
profile plus the error. The source `forcing` consists of the linear
operator on the error, a collision-form source `microscopicPart`, and
a smaller general remainder. `difference_equation` proves this equation
along every free line, directly from the two profile equations.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

variable {ε S U V W : ℝ} {g A : Gas}

private theorem quadratic_difference {f a : Series} (hf : Strip S f) (ha : Strip S a)
    (hd : Strip S (f - a)) {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    collision (f t) (f t) z = collision (a t) (a t) z +
      (collision ((f - a) t) ((f - a) t) z + 2 * collision (a t) ((f - a) t) z) := by
  apply sub_eq_iff_eq_add'.mp
  unfold collision Γ
  rw [← integral_sub (hf.integrable hf ht _ _) (ha.integrable ha ht _ _),
    ← integral_const_mul 2, ← integral_add (hd.integrable hd ht _ _)
      ((ha.integrable hd ht _ _).const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gammaTerm, QplusTerm, atX, Pi.sub_apply]
  ring

private theorem linear_difference {f a : Series} (hf : Strip S f) (ha : Strip S a)
    {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    linear (f t) z = linear (a t) z + linear ((f - a) t) z := by
  apply sub_eq_iff_eq_add'.mp
  have hm := (maxwell_step S 0).src
  unfold linear collision Γ
  rw [← integral_sub (hm.integrable hf ht _ _) (hm.integrable ha ht _ _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gammaTerm, QplusTerm, atX, Pi.sub_apply]
  ring

/-- Signed collision terms in the error equation, with the residual
terms multiplied by ε to put them on the same scale. -/
def microscopicPart (ε : ℝ) (e a f₁ f₂ f₃ : Series) : Series := fun t z =>
  (collision (e t) (e t) z + 2 * collision (a t) (e t) z) -
    ε * (linear (f₁ t) z + collision (f₂ t) (f₃ t) z)

/-- Full transport source, with `p` the microscopic part and `r` the
general residual. -/
def forcing (ε : ℝ) (e p r : Series) : Series := fun t z =>
  2 * ε⁻¹ ^ 2 * linear (e t) z + ε⁻¹ * p t z - r t z

private theorem difference_rhs {f a f₁ f₂ f₃ r : Series}
    (he : 0 < ε) (hf : Strip S f) (ha : Strip S a) (hd : Strip S (f - a))
    {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    (ε⁻¹ * collision (f t) (f t) z + 2 * ε⁻¹ ^ 2 * linear (f t) z) -
      (ε⁻¹ * collision (a t) (a t) z + 2 * ε⁻¹ ^ 2 * linear (a t) z +
        linear (f₁ t) z + collision (f₂ t) (f₃ t) z + r t z) =
    forcing ε (f - a) (microscopicPart ε (f - a) a f₁ f₂ f₃) r t z := by
  rw [quadratic_difference hf ha hd ht, linear_difference hf ha ht, forcing, microscopicPart,
    mul_sub ε⁻¹, ← mul_assoc ε⁻¹ ε, inv_mul_cancel₀ he.ne']
  ring

/-- Difference equation, retaining the residual decomposition and the
bounds on its factors. -/
theorem difference_equation (he : 0 < ε) (hg : Fluctuation ε S g)
    (hA : Approximation ε S U V W A) :
    ∃ (E : ℝ) (f₁ f₂ f₃ r : Gas), Controlled S (g - A) E ∧
      Controlled S f₁ V ∧ Controlled S f₂ V ∧ Controlled S f₃ V ∧ Controlled S r W ∧
      Evolves ε S (jet [] (g - A))
        (forcing ε (jet [] (g - A))
          (microscopicPart ε (jet [] (g - A)) (jet [] A)
            (jet [] f₁) (jet [] f₂) (jet [] f₃)) (jet [] r)) := by
  obtain ⟨ha, f₁, f₂, f₃, r, h₁, h₂, h₃, hr, hd⟩ := hA
  obtain ⟨B, hb⟩ := hg.controlled
  have h := hb.sub ha
  refine ⟨_, f₁, f₂, f₃, r, h, h₁, h₂, h₃, hr, ?_⟩
  intro t ht z
  refine ((hg.flow t ht z.1 z.2).sub (hd t ht z.1 z.2)).congr_deriv ?_
  have h₀ : ([] : List (Fin 3)).length ≤ 6 := by simp
  exact difference_rhs (f₁ := jet [] f₁) (f₂ := jet [] f₂) (f₃ := jet [] f₃) (r := jet [] r)
    he (hb.strip h₀) (ha.strip h₀) (h.strip h₀) ht (freeX ε t z.1 z.2, z.2)

end BoltzmannBlowup.Fluid.Energy
