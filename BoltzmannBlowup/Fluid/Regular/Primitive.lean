module

public import BoltzmannBlowup.Fluid.Regular.Absorption
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time primitives on the closed regular slab

Continuity and differentiation of the characteristic integrals in
`sec:regular`. The moving upper endpoint is handled by scaling to a
fixed interval, and the derivative includes both one-sided endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Regular

/-- A bounded continuous integrand on a fixed time interval gives a
continuous primitive with a varying endpoint and auxiliary variables. -/
theorem continuousOn_timeIntegral {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {S : Set α} {T B : ℝ} {t : α → ℝ}
    {f : α → ℝ → ℝ} (ht : ContinuousOn t S) (ht' : MapsTo t S (Icc 0 T))
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 T))
    (hb : ∀ x ∈ S, ∀ u ∈ Icc 0 T, |f x u| ≤ B) :
    ContinuousOn (fun x => ∫ s in Icc 0 (t x), f x s) S := by
  let g := fun x u => f x (t x * u)
  have hm (x : α) (hx : x ∈ S) (u : ℝ) (hu : u ∈ Icc 0 1) : t x * u ∈ Icc 0 T :=
    ⟨mul_nonneg (ht' hx).1 hu.1,
      (mul_le_of_le_one_right (ht' hx).1 hu.2).trans (ht' hx).2⟩
  have hc : ContinuousOn (fun x => ∫ u in Icc (0 : ℝ) 1, g x u) S := by
    refine continuousOn_of_dominated (bound := fun _ => B) ?_ ?_
      (integrableOn_const measure_Icc_lt_top.ne) ?_
    · intro x hx
      have h : ContinuousOn (g x) (Icc 0 1) :=
        hf.comp (f := fun u => (x,t x * u)) (by fun_prop) (fun u hu => ⟨hx, hm x hx u hu⟩)
      exact h.aestronglyMeasurable measurableSet_Icc
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs]
      exact hb x hx _ (hm x hx u hu)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hf.comp (f := fun x => (x,t x * u))
        (continuousOn_id.prodMk (ht.mul continuousOn_const)) (fun x hx => ⟨hx,hm x hx u hu⟩)
  refine (ht.mul hc).congr ?_
  intro x hx
  simp only [Pi.mul_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ht' hx).1,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f x) (t x)).symm

/-- The derivative of a primitive on a closed interval is computed from
within that same interval. -/
theorem derivWithin_timeIntegral {T t : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ s in Icc 0 u, f s) (f t) (Icc 0 T) t := by
  let g := fun s => f (max 0 (min T s))
  have hgc : Continuous g := hc.comp_continuous
    (f := fun s => max 0 (min T s)) (by fun_prop)
    (fun s => ⟨le_max_left ..,max_le (ht.1.trans ht.2) (min_le_left ..)⟩)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : g s = f s := by
    unfold g
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 t)
    (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).hasDerivWithinAt (s := Icc 0 T)
  rw [he t ht] at hd
  have h (u : ℝ) (hu : u ∈ Icc 0 T) :
      (∫ s in Icc 0 u, f s) = ∫ s in (0 : ℝ)..u, g s := by
    rw [intervalIntegral.integral_of_le hu.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun s hs => (he s ⟨hs.1,hs.2.trans hu.2⟩).symm)
  exact hd.congr h (h t ht)

/-- A continuous derivative on a closed time interval recovers the
characteristic integral equation there. -/
theorem timeIntegral_of_derivWithin {T t : ℝ} {f g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (g s) (Icc 0 T) s) (ht : t ∈ Icc 0 T) :
    f t = f 0 + ∫ s in Icc 0 t, g s := by
  have hb : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hf : ContinuousOn f (Icc 0 t) :=
    fun s hs => (hd s (hb hs)).continuousWithinAt.mono hb
  have hi : IntervalIntegrable g volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hc.mono hb).integrableOn_Icc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hf _ hi]
  · ring
  · intro s hs
    exact (hd s (hb (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))

end BoltzmannBlowup.Fluid.Regular
