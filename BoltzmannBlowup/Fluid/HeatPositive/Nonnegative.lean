module

public import BoltzmannBlowup.Fluid.HeatPositive.Contact
public import BoltzmannBlowup.Fluid.HeatPositive.Algebra

/-!
# Whole-space nonnegativity for the temperature

For §2 (`sec:regular`, `eq:approx`) a negative lower barrier growing
quadratically in space localizes the comparison. Its amplitude is sent
to zero at each fixed space-time point.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {S B δ t : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Uniform bound on the squared speed of the fluid velocity. -/
theorem speed_bound (hu : HydroSolution S U p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ x, ‖U t x‖ ^ 2 ≤ B := by
  choose C hc hd using fun i => (hu.velocity i).bounds []
  refine ⟨∑ i, C i ^ 2,Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  intro t ht x
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : |U t x i| ≤ C i := (hd i t ht).1 x
  exact sq_le_sq.mpr (he.trans (le_abs_self _))

/-- The negative comparison function at spatial infinity. -/
def lower (δ B t : ℝ) (x : Vel) : ℝ :=
  -δ * Real.exp t * (19 + B + ‖x‖ ^ 2)

/-- The squared speed compensates for the drift term in the barrier. -/
theorem lower_strict (x : Vel) (hδ : 0 < δ) (hB : ‖U t x‖ ^ 2 ≤ B) :
    Strict S U (lower δ B) t x := by
  let k := -δ * Real.exp t
  refine ⟨k * (19+B+‖x‖^2),fun i => k * (2 * x i),fun _ => k * 2,?_,?_,?_⟩
  · exact (((Real.hasDerivAt_exp t).const_mul (-δ)).mul_const _).hasDerivWithinAt
  · intro i
    have hx : Row (fun s => ‖ray x i s‖ ^ 2) (2 * x i) 2 := by
      simpa only [sub_zero] using ray_sq x 0 i
    exact (hx.shift (19+B)).scale _
  · have hk : k < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (Real.exp_pos _)
    have hm : 18 < 19 + B + ‖x‖^2 + 2 * ⟪x,U t x⟫ := by
      have hn := sq_nonneg ‖x + U t x‖
      rw [norm_add_sq_real] at hn
      linarith only [hB,hn]
    have he := mul_lt_mul_of_neg_left hm hk
    rw [← dot] at he
    simp only [Fin.sum_univ_three] at he ⊢
    linarith only [he]

/-- At large distance the lower barrier lies below any uniformly bounded solution. -/
theorem lower_far {x : Vel} {C : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hc : |θ t x| ≤ C) (hx : 1 + C / δ ≤ ‖x‖) : lower δ B t x ≤ θ t x := by
  have hy : C / δ ≤ 19 + B + ‖x‖ ^ 2 := by
    nlinarith only [hx,hB,sq_nonneg (‖x‖ - 1),norm_nonneg x]
  have hz : C ≤ δ * Real.exp t * (19 + B + ‖x‖ ^ 2) := by
    refine ((div_le_iff₀' hδ).mp hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right hδ.le (Real.one_le_exp_iff.mpr ht)
  unfold lower
  rw [neg_mul,neg_mul]
  exact (neg_le_neg hz).trans (neg_le.mp (neg_le_abs _ |>.trans hc))

end BoltzmannBlowup.Fluid.Thermal.Positive

namespace BoltzmannBlowup.Fluid.Thermal

open Thermal.Positive

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Nonnegative initial data yield a nonnegative solution on the whole closed slab. -/
theorem Heat.nonnegative (hu : HydroSolution S U p) (h : Heat S U θ)
    (hi : ∀ x, 0 ≤ θ 0 x) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Vel) : 0 ≤ θ t x := by
  obtain ⟨B,hB,hb⟩ := speed_bound hu
  obtain ⟨C,_,hc⟩ := h.bounds []
  have he (δ : ℝ) (hδ : 0 < δ) : lower δ B t x ≤ θ t x := by
    refine comparison h (1 + C / δ) (b := lower δ B) ?_ ?_ ?_ ?_ t ht x
    · unfold Function.uncurry lower
      fun_prop
    · intro y
      refine le_trans ?_ (hi y)
      unfold lower
      rw [neg_mul,neg_mul]
      exact neg_nonpos.mpr (by positivity)
    · intro s hs y hy
      exact lower_far hδ hB hs.1 ((hc s hs).1 y) hy
    · intro s hs y _
      exact ⟨lower δ B,EventuallyEq.rfl,lower_strict y hδ (hb s ⟨hs.1.le,hs.2⟩ y)⟩
  have htend : Tendsto (fun δ => lower δ B t x) (𝓝[>] 0) (𝓝 (lower 0 B t x)) := by
    exact (show Continuous (fun δ => lower δ B t x) by unfold lower; fun_prop).continuousWithinAt
  simpa [lower] using le_of_tendsto htend (eventually_mem_nhdsWithin.mono he)

end BoltzmannBlowup.Fluid.Thermal
