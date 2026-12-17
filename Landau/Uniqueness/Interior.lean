module

public import Landau.Construction.Classical
public import Landau.Kernel.Transport

/-!
# Competitors with the equation only at positive times

For uniqueness in §4.1, the competitor may be merely continuous up to
its initial datum. The velocity derivatives and the transport equation
are imposed in the open time interval. Absolute convergence of the
matrix entries follows from the slab bound. A competitor satisfying the
pointwise physical equation enters this class by the chain rule in
time and position at each fixed velocity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Landau

/-- The interior-time comparison class of Theorem 1. No derivative is
prescribed at the initial endpoint. -/
structure CompetitorInterior (ε : ℝ) (f : Gas) : Prop where
  /-- Initial value (1.2). -/
  datum_eq : ∀ x v, f 0 x v = datum ε x v
  /-- Nonnegativity throughout the pre-focusing interval. -/
  nonneg : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ f t x v
  /-- Joint continuity up to the initial datum on each closed slab. -/
  continuous : ∀ T ∈ Ico (0 : ℝ) 1, ContinuousOn
    (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ)
  /-- Two continuous velocity derivatives at each positive time and fixed position. -/
  velocity : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, ContDiff ℝ 2 (f t x)
  /-- The material derivative on every free line at strictly positive times. -/
  equation : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x v,
    HasDerivAt (fun r => f r (x + r • v) v) (collision (f t (x + t • v)) v) t
  /-- The envelope constant may depend on the slab. -/
  bound : ∀ T ∈ Ico (0 : ℝ) 1, ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
    f t x v ≤ A * P (x + (1 - t) • v) v

/-- Comparison with competitors having only a continuous initial value. -/
def UniqueInterior (ε : ℝ) (f : Gas) : Prop :=
  ∀ h : Gas, CompetitorInterior ε h → ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, h t x v = f t x v

variable {ε t : ℝ} {f : Gas}

/-- The original comparison class is contained in the interior-time class. -/
theorem Competitor.toInterior (hf : Competitor ε f) : CompetitorInterior ε f where
  datum_eq := hf.datum_eq
  nonneg := hf.nonneg
  continuous := hf.continuous
  velocity := fun _ ht => hf.velocity _ (Ioo_subset_Ico_self ht)
  equation := fun _ ht x v =>
    (hf.equation.2 _ (Ioo_subset_Ico_self ht) x v).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  bound := hf.bound

/-- The interior-time result implies the right-derivative formulation. -/
theorem UniqueInterior.beforeFocus (hf : UniqueInterior ε f) : UniqueBeforeFocus ε f :=
  fun h hh => hf h hh.toInterior

/-- The Coulomb integral occurring in the comparison class is absolutely
convergent, even at the initial time. -/
theorem CompetitorInterior.finiteCollision (hf : CompetitorInterior ε f)
    (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) : FiniteCollision (f t x) v := by
  obtain ⟨A, hA⟩ := hf.bound _ ht
  have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
  have hc : Continuous (f t x) :=
    (hf.continuous _ ht).comp_continuous
      (f := fun w : Vel => (t, x, w)) (by fun_prop) (fun _ => ⟨ht', trivial⟩)
  apply (finiteCollision_iff hc.measurable).mpr
  refine ((coulomb_partner_integrable (sub_pos.mpr ht.2) x v).const_mul A).mono'
    (by fun_prop) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hf.nonneg _ ht x w)),
    mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hA _ ht' x w) (by positivity)

/-- Chain rule at a positive time. Only the time and position variables
must be jointly differentiable at each fixed velocity. -/
theorem hasDerivAt_characteristic (ht : t ∈ Ioo (0 : ℝ) 1) (x v : Vel)
    (hd : DifferentiableAt ℝ (fun z : ℝ × Vel => f z.1 z.2 v) (t, x)) :
    HasDerivAt (fun r => f r (x - t • v + r • v) v)
      (deriv (fun r => f r x v) t + fderiv ℝ (fun y => f t y v) x v) t := by
  let F : Gas := fun r y _ => f r y v
  have hF : DifferentiableAt ℝ (fun z : ℝ × Phase => F z.1 z.2.1 z.2.2) (t, x, v) :=
    hd.comp (t, x, v) (f := fun z : ℝ × Phase => (z.1, z.2.1)) (by fun_prop)
  have h := hasDerivWithinAt_characteristic (f := F) (Ioo_subset_Ico_self ht) x v
    hF.differentiableWithinAt
  rw [transportDerivative, derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2)] at h
  exact h.hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- Interior comparison for the physical equation (1.1), written with
ordinary time and position derivatives. -/
theorem UniqueInterior.pointwise (hf : UniqueInterior ε f) (h : Gas)
    (h₀ : ∀ x v, h 0 x v = datum ε x v)
    (hn : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ h t x v)
    (hc : ∀ T ∈ Ico (0 : ℝ) 1, ContinuousOn
      (fun p : ℝ × Phase => h p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, ContDiff ℝ 2 (h t x))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x v,
      DifferentiableAt ℝ (fun z : ℝ × Vel => h z.1 z.2 v) (t, x))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x v,
      deriv (fun r => h r x v) t + fderiv ℝ (fun y => h t y v) x v = collision (h t x) v)
    (hb : ∀ T ∈ Ico (0 : ℝ) 1, ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      h t x v ≤ A * P (x + (1 - t) • v) v) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, h t x v = f t x v := by
  refine hf h ⟨h₀, hn, hc, hv, ?_, hb⟩
  intro t ht x v
  have hl := hasDerivAt_characteristic (f := h) ht (x + t • v) v (hd t ht _ v)
  rw [add_sub_cancel_right, he t ht] at hl
  exact hl

end Landau
