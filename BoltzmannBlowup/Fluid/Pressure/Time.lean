module

public import BoltzmannBlowup.Fluid.Pressure.Product
public import BoltzmannBlowup.Fluid.Regular.Primitive

/-!
# Integration in time on the closed fluid slab

In reconstructing the pressure of `eq:NS` for `sec:regular`, the equations are first
obtained in integrated form. These lemmas handle both endpoints and
provide the product-measure integrability needed for Fubini.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

/-- Lebesgue measure on a spatial slab up to time t. -/
abbrev slab (t : ℝ) : Measure (ℝ × Vel) :=
  (volume.restrict (Icc 0 t)).prod volume

/-- Time primitive starting at zero. -/
def primitive (f : Scalar) : Scalar := fun t x => ∫ s in Icc 0 t, f s x

/-- Integrated equation for a scalar field. -/
def Evolves (S : ℝ) (f g : Scalar) : Prop :=
  ∀ t ∈ Icc 0 S, f t - f 0 = primitive g t

variable {S t : ℝ} {f g : Scalar}

/-- Absolute integrability on a product slab follows from joint
measurability and uniform bounds for the integrals on slices. -/
theorem integrable_slab {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → Vel → E} {B : ℝ} (hm : AEStronglyMeasurable (Function.uncurry F) (slab t))
    (h : ∀ s ∈ Icc 0 t, Integrable (F s) ∧ (∫ x, ‖F s x‖) ≤ B) :
    Integrable (Function.uncurry F) (slab t) := by
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (h s hs).1
  · refine IntegrableOn.of_bound measure_Icc_lt_top hm.norm.integral_prod_right' B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (h s hs).2

/-- Joint measurability from continuity on a larger slab. -/
theorem measurable_slab {E : Type*} [NormedAddCommGroup E] {F : ℝ × Vel → E}
    (h : ContinuousOn F (Icc 0 S ×ˢ univ)) (ht : t ∈ Icc 0 S) :
    AEStronglyMeasurable F (slab t) := by
  rw [slab, Measure.restrict_prod_eq_prod_univ]
  exact (h.mono (prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl)).aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)

/-- Continuity in time at fixed spatial position. -/
theorem time_cont (hf : SobolevSlab S f) (x : Vel) :
    ContinuousOn (fun s => f s x) (Icc 0 S) :=
  hf.joint.comp (f := fun s => (s, x)) (by fun_prop) (fun _ hs => ⟨hs, trivial⟩)

/-- Integrability on the subinterval with the moving endpoint. -/
theorem time_int (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) (x : Vel) :
    IntegrableOn (fun s => f s x) (Icc 0 t) :=
  ((time_cont hf x).mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc

/-- Fundamental theorem of calculus for a continuous function whose
derivative on the open interval has a continuous extension. -/
theorem integrated {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 S))
    (hv : ContinuousOn v (Icc 0 S)) (hd : ∀ s ∈ Ioo 0 S, HasDerivAt u (v s) s)
    (ht : t ∈ Icc 0 S) : u t - u 0 = ∫ s in Icc 0 t, v s := by
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl ht.2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hu.mono hsub)
    (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hv.mono hsub).integrableOn_Icc)).symm

/-- The integrated equation determines even the endpoint derivatives. -/
theorem Evolves.deriv (h : Evolves S f g) (hg : SobolevSlab S g)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    HasDerivWithinAt (fun s => f s x) (g t x) (Icc 0 S) t := by
  have he (r : ℝ) (hr : r ∈ Icc 0 S) :
      f r x = f 0 x + ∫ s in Icc 0 r, g s x :=
    (sub_eq_iff_eq_add'.mp (congrFun (h r hr) x))
  exact ((Regular.derivWithin_timeIntegral (time_cont hg x) ht).const_add (f 0 x)).congr
    he (he t ht)

/-- Addition of integrated equations. -/
theorem Evolves.add {a b : Scalar} (h : Evolves S f g) (h' : Evolves S a b)
    (hg : SobolevSlab S g) (hb : SobolevSlab S b) :
    Evolves S (f + a) (g + b) := by
  intro t ht
  simp only [Pi.add_apply, add_sub_add_comm, h t ht, h' t ht]
  funext x
  exact (integral_add (time_int hg ht x) (time_int hb ht x)).symm

/-- Finite summation of the integrated equations. -/
theorem Evolves.sum {F G : Idx → Scalar} (h : ∀ i, Evolves S (F i) (G i))
    (hg : ∀ i, SobolevSlab S (G i)) : Evolves S (∑ i, F i) (∑ i, G i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact ((h 0).add (h 1) (hg 0) (hg 1)).add (h 2) ((hg 0).add (hg 1)) (hg 2)

/-- Product rule in integrated form. -/
theorem Evolves.mul {a b : Scalar} (h : Evolves S f g) (h' : Evolves S a b)
    (hf : SobolevSlab S f) (ha : SobolevSlab S a) (hg : SobolevSlab S g)
    (hb : SobolevSlab S b) :
    Evolves S (f * a) (g * a + f * b) := by
  intro t ht
  funext x
  refine integrated ((time_cont hf x).mul (time_cont ha x))
    (((time_cont hg x).mul (time_cont ha x)).add
      ((time_cont hf x).mul (time_cont hb x))) ?_ ht
  intro s hs
  have hns := Icc_mem_nhds hs.1 hs.2
  have hs' := Ioo_subset_Icc_self hs
  exact ((h.deriv hg hs' x).hasDerivAt hns).mul ((h'.deriv hb hs' x).hasDerivAt hns)

end BoltzmannBlowup.Fluid.Pressure
