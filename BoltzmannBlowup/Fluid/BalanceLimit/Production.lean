module

public import BoltzmannBlowup.Fluid.BalanceLimit.Entropy
public import BoltzmannBlowup.Fluid.Renormalized.Source

/-!
# Uniform control of partial production

Integrate the entropy production in partner velocity and scattering angle.
The resulting phase density on the slab has a uniform integral, as needed
for the passage to the renormalised equation in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

variable {ε U t n : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

/-- The contribution to capped entropy production before integrating
in time and phase. -/
def cost (n : ℝ) (G : Gas) (p : ℝ × Phase) :=
  ∫ b, Capped.production n G p.1 (p.2.1,p.2.2,b) ∂collisionMeasure

/-- Partial production is the unscaled partial production multiplied by
the cap factor. -/
theorem cost_eq (n : ℝ) (G : Gas) (p : ℝ × Phase) :
    cost n G p = Capped.factor n (rho G p.1 p.2.1) *
      Renormalized.partialProduction (G p.1 p.2.1) p.2.2 := by
  simp only [cost,Capped.production,Renormalized.partialProduction,integral_const_mul]

/-- Group the phase variables together before integrating the production. -/
theorem product_integrable (ha : Approximation ε f a F) (hU : 0 ≤ U) (i : ℕ) :
    Integrable (fun z : (ℝ × Phase) × CollisionSpace =>
      Capped.production (a i) (F i) z.1.1 (z.1.2.1,z.1.2.2,z.2))
      ((Renormalized.slab 0 U).prod collisionMeasure) := by
  let μ := volume.restrict (Icc 0 U)
  have h₁ := measurePreserving_prodAssoc μ ((volume : Measure Vel).prod (volume : Measure Vel))
    collisionMeasure
  have h₂ := (MeasurePreserving.id μ).prod
    (measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) collisionMeasure)
  exact (h₂.comp h₁).integrable_comp_of_integrable
    ((ha.solution i).production_spacetime (ha.spatial i) hU)

private theorem cost_slice (ha : Approximation ε f a F) (ht : 0 ≤ t) (i : ℕ) :
    (∫ z : Phase, cost (a i) (F i) (t,z) ∂volume.prod volume) =
      Capped.dissipation (a i) (F i) t := by
  have h₁ := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel)
    collisionMeasure
  have hi := (ha.solution i).production_integrable (ha.spatial i) ht
  refine (integral_prod _ (h₁.integrable_comp_of_integrable hi)).symm.trans ?_
  exact h₁.integral_comp (MeasurableEquiv.measurableEmbedding _) _

/-- The uniform entropy-dissipation estimate for the partial production. -/
theorem cost_budget (ha : Approximation ε f a F) (hU : 0 ≤ U) :
    Budget (Renormalized.slab 0 U) (fun i => cost (a i) (F i)) := by
  have hi (i) : Integrable (cost (a i) (F i)) (Renormalized.slab 0 U) :=
    (product_integrable ha hU i).integral_prod_left
  refine ⟨fun i => (slab_time U).mono fun p hp => integral_nonneg fun b =>
    (ha.solution i).production_nonneg hp.1 (p.2.1,p.2.2,b),hi,
    |ε^2 * entropy f| + 1,by positivity,fun i => ?_⟩
  rw [integral_prod _ (hi i)]
  refine le_trans ?_ ((ha.production_bound i hU).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  exact le_of_eq (integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono
    fun _ ht => cost_slice ha ht.1 i))

/-- Integrability in the partner variables of the production without
the cap, almost everywhere on the time-phase slab. -/
theorem cost_ae (ha : Approximation ε f a F) (hU : 0 ≤ U) (i : ℕ) :
    ∀ᵐ p ∂Renormalized.slab 0 U,
      Integrable (fun b => Moments.production (F i p.1 p.2.1) (p.2.2,b)) collisionMeasure := by
  filter_upwards [slab_time U,(product_integrable ha hU i).prod_right_ae] with p ht hp
  have hk := ((ha.solution i).factor_bounds ht.1 p.2.1).1
  refine (hp.const_mul (Capped.factor (a i) (rho (F i) p.1 p.2.1))⁻¹).congr ?_
  exact ae_of_all _ fun b => inv_mul_cancel_left₀ hk.ne' _

end BoltzmannBlowup.Fluid.Global.Passage
