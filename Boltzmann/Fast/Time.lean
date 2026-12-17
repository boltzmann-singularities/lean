module

public import Boltzmann.Fast.JetAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives across the focusing time

In the final argument of §5 we first integrate the continuous extension
of a derivative separately on the two sides of time one. We then identify
it as the actual derivative, including at one and at the slab endpoints.
Differentiating the resulting identity on a compact time interval also
gives commutation with every coordinate partial derivative.

Section 5 (`sec:limit`). See `Fast.TimeOn.chain` and `Fast.TimeOn.drift`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory

/-- A pure time derivative at fixed position and velocity, with one-sided
derivatives at the endpoints of the interval. -/
def TimeOn (S : Set ℝ) (f g : Gas) : Prop :=
  ∀ t ∈ S, ∀ x v, HasDerivWithinAt (fun a => f a x v) (g t x v) S t

variable {a b t : ℝ} {S : Set ℝ} {f g : Gas}

/-- Restrict joint continuity to a fixed phase point. -/
theorem Joint.time (hf : Joint S f) (x v : Vel) :
    ContinuousOn (fun t => f t x v) S :=
  ContinuousOn.comp hf (f := fun t => (t, x, v)) (by fun_prop) (fun _ ht => ⟨ht, mem_univ _⟩)

/-- A continuous integrand in the increments gives a one-sided derivative. -/
theorem derivative_of_increments {F G : ℝ → ℝ} (hg : ContinuousOn G (Icc a b))
    (he : ∀ t ∈ Icc a b, F t - F a = ∫ s in a..t, G s)
    (ht : t ∈ Icc a b) : HasDerivWithinAt F (G t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b)
    ((hg.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg _ ht)
  have hd (r : ℝ) (hr : r ∈ Icc a b) : F r = (∫ s in a..r, G s) + F a :=
    (sub_eq_iff_eq_add.mp (he r hr))
  exact (h.add_const (F a)).congr hd (hd t ht)

/-- One removable time in a differentiability assertion on a closed interval. -/
theorem derivative_across_one {F G : ℝ → ℝ} (hf : ContinuousOn F (Icc a b))
    (hg : ContinuousOn G (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ 1 → HasDerivAt F (G t) t)
    (ht : t ∈ Icc a b) : HasDerivWithinAt F (G t) (Icc a b) t := by
  have hi {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      IntervalIntegrable G volume x y :=
    (hg.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have he {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y)
      (ho : ∀ r ∈ Ioo x y, r ≠ 1) : F y - F x = ∫ s in x..y, G s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (hf.mono (Icc_subset_Icc hx hy))
      (fun r hr => hd r ⟨hx.trans_lt hr.1, hr.2.trans_le hy⟩ (ho r hr))
      (hi hx hy hxy)).symm
  refine derivative_of_increments hg ?_ ht
  intro r hr
  by_cases ha : 1 ≤ a
  · exact he le_rfl hr.2 hr.1 (fun _ h => (ha.trans_lt h.1).ne')
  by_cases hr' : r ≤ 1
  · exact he le_rfl hr.2 hr.1 (fun _ h => (h.2.trans_le hr').ne)
  have h₁ := (lt_of_not_ge ha).le
  have h₂ := (lt_of_not_ge hr').le
  have h₃ := h₂.trans hr.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl h₃ h₁) (hi h₁ hr.2 h₂),
    ← he le_rfl h₃ h₁ (fun _ h => h.2.ne), ← he h₁ hr.2 h₂ (fun _ h => h.1.ne')]
  ring

/-- Identifying the jointly continuous extension of an ordinary time derivative. -/
theorem timeOn_across_one (hf : Joint (Icc a b) f) (hg : Joint (Icc a b) g)
    (hd : ∀ t ∈ Ioo a b, t ≠ 1 → ∀ x v, HasDerivAt (fun u => f u x v) (g t x v) t) :
    TimeOn (Icc a b) f g :=
  fun _ ht x v => derivative_across_one (hf.time x v) (hg.time x v)
    (fun r hr hr' => hd r hr hr' x v) ht

/-- The derivative at an interior time is an ordinary derivative. -/
theorem TimeOn.interior (h : TimeOn (Icc a b) f g) (ht : t ∈ Ioo a b) (x v : Vel) :
    HasDerivAt (fun u => f u x v) (g t x v) t :=
  (h t (Ioo_subset_Icc_self ht) x v).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Integrate at a fixed phase point. -/
theorem TimeOn.increments (h : TimeOn (Icc a b) f g) (hf : Joint (Icc a b) f)
    (hg : Joint (Icc a b) g) (ht : t ∈ Icc a b) (z : Vel × Vel) :
    atTime f t z - atTime f a z = ∫ s in a..t, atTime g s z := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((hf.time z.1 z.2).mono (Icc_subset_Icc le_rfl ht.2)) (fun r hr => ?_)
    (((hg.time z.1 z.2).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)).symm
  exact h.interior ⟨hr.1, hr.2.trans_le ht.2⟩ z.1 z.2

/-- Differentiate a compact time integral along one phase direction. -/
theorem Jets.integral_axis (hg : Jets (Icc a b) g) (ht : t ∈ Icc a b)
    (i : PhaseIndex) (z : Vel × Vel) :
    HasDerivAt (fun u : ℝ => ∫ s in a..t, atTime g s (z + u • phaseAxis i))
      (∫ s in a..t, atTime (Fast.axis i g) s z) 0 := by
  let k (u s : ℝ) := atTime g s (z + u • phaseAxis i)
  let d (u s : ℝ) := atTime (Fast.axis i g) s (z + u • phaseAxis i)
  have hc : ContinuousOn (Function.uncurry d) (Icc (-1) 1 ×ˢ Icc a b) :=
    ContinuousOn.comp (hg.axis i).continuous
      (f := fun p : ℝ × ℝ => (p.2, z + p.1 • phaseAxis i)) (by fun_prop)
      (fun _ hp => ⟨hp.2, mem_univ _⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hsub : Ioc a t ⊆ Icc a b := fun _ h => ⟨h.1.le, h.2.trans ht.2⟩
  have h₀ (u : ℝ) : IntegrableOn (k u) (Ioc a t) :=
    (hg.continuous.time _ _).integrableOn_Icc.mono_set hsub
  have h₁ : IntegrableOn (d 0) (Ioc a t) :=
    ((hg.axis i).continuous.time _ _).integrableOn_Icc.mono_set hsub
  have hd : HasDerivAt (fun u => ∫ s in Ioc a t, k u s) (∫ s in Ioc a t, d 0 s) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := k) (F' := d)
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      (Eventually.of_forall fun u => (h₀ u).aestronglyMeasurable)
      (h₀ 0) h₁.aestronglyMeasurable ?_ (integrable_const M) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u hu
      exact hM (u, s) ⟨Ioo_subset_Icc_self hu, hsub hs⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u _
      exact hasDerivAt_axis ((hg.smooth s (hsub hs)).differentiable (by simp)) i z u
  simp only [intervalIntegral.integral_of_le ht.1]
  simpa only [k, d, zero_smul, add_zero] using hd

/-- Commuting a Cartesian partial derivative with the time derivative,
without an assumption of mixed differentiability. -/
theorem TimeOn.axis (h : TimeOn (Icc a b) f g) (hf : Jets (Icc a b) f)
    (hg : Jets (Icc a b) g) (i : PhaseIndex) :
    TimeOn (Icc a b) (Fast.axis i f) (Fast.axis i g) := by
  intro t ht x v
  refine derivative_of_increments ((hg.axis i).continuous.time x v) ?_ ht
  intro r hr
  have h₁ {s : ℝ} (hs : s ∈ Icc a b) :=
    hasDerivAt_axis ((hf.smooth s hs).differentiable (by simp)) i (x,v) 0
  have hd := (h₁ hr).sub (h₁ (left_mem_Icc.mpr (ht.1.trans ht.2)))
  have he : (fun u : ℝ => atTime f r ((x,v) + u • phaseAxis i)) -
      (fun u : ℝ => atTime f a ((x,v) + u • phaseAxis i)) =
      (fun u : ℝ => ∫ s in a..r, atTime g s ((x,v) + u • phaseAxis i)) :=
    funext fun _ => h.increments hf.continuous hg.continuous hr _
  rw [he] at hd
  simpa only [zero_smul, add_zero, atTime] using hd.unique (hg.integral_axis hr i (x,v))

/-- All Cartesian chains commute with time on the closed interval. -/
theorem TimeOn.chain (h : TimeOn (Icc a b) f g) (hf : Jets (Icc a b) f)
    (hg : Jets (Icc a b) g) (I : List PhaseIndex) :
    TimeOn (Icc a b) (Fast.chain I f) (Fast.chain I g) := by
  induction I using List.reverseRecOn with
  | nil => exact h
  | append_singleton I i ih =>
    rw [chain_last, chain_last]
    exact ih.axis (hf.chain I) (hg.chain I) i

/-- Passing a derivative through the finite sum giving the drift. -/
theorem TimeOn.drift (h : TimeOn (Icc a b) f g) (hf : Jets (Icc a b) f)
    (hg : Jets (Icc a b) g) : TimeOn (Icc a b) (Fast.drift f) (Fast.drift g) := by
  intro t ht x v
  simp only [drift_sum, Finset.sum_apply, Pi.mul_apply, velocity]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (h.axis hf hg (.inl i) t ht x v).const_mul (v i)

end Boltzmann.Fast
