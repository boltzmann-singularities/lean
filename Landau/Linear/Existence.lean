module

public import Landau.Linear.Residual
public import Landau.Linear.Mixed

/-!
# Existence for the linear equation on each time slab

In §3.1 of `sec:construction`, the increment of the solution of (3.3)
(`eq:delay`) solves a linear equation with source and zero initial value.
`exists_solution` proves this step for smooth columns and source
with common compact support. The construction uses a symmetric Euler
scheme in place of Fourier–Galerkin approximation. No uniform ellipticity
is assumed. The limiting equation holds with derivatives within the
closed time slab, so it includes both one-sided derivatives at the joins.
-/

@[expose] public section

noncomputable section
open Set Filter Topology Metric

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b t : ℝ} {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ}

private theorem between_nearby {x y z δ : ℝ} (hx : |x - t| ≤ δ)
    (hy : |y - t| ≤ δ) (hz : z ∈ uIcc x y) : |z - t| ≤ δ := by
  rcases mem_uIcc.mp hz with h | h
  · exact abs_le.mpr ⟨(abs_le.mp hx).1.trans (sub_le_sub_right h.1 _),
      (sub_le_sub_right h.2 _).trans (abs_le.mp hy).2⟩
  · exact abs_le.mpr ⟨(abs_le.mp hy).1.trans (sub_le_sub_right h.1 _),
      (sub_le_sub_right h.2 _).trans (abs_le.mp hx).2⟩

/-- The mesh limit solves the nondivergence form linear equation, including
the time derivatives from within the slab at each endpoint. -/
theorem Controlled.evolution_equation [FiniteDimensional ℝ E] (c : Controlled a b V F)
    (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun s => evolution V F a s x)
      (diffusion (fun i => V i t x) (evolution V F a t) x + F t x) (Icc a b) t := by
  let A := diffusion (fun i => V i t x) (evolution V F a t) x + F t x
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := c.near_rhs ht x hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t (half_pos hδ))] with s hs hst
  rw [mem_ball, Real.dist_eq] at hst
  have hs' := (tendsto_gridTime hs.1).mono_left mesh_le
  have ht' := (tendsto_gridTime ht.1).mono_left mesh_le
  have hl := (((c.tendsto_sample hs x).sub (c.tendsto_sample ht x)).sub
    ((hs'.sub ht').mul_const A)).abs
  have hr := (hs'.sub ht').abs.const_mul ε
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [mesh_small, h, Metric.tendsto_nhds.mp ht' δ hδ,
    Metric.tendsto_nhds.mp hs' (δ / 2) (half_pos hδ)] with r hr' he ht₀ hs₀
  rw [Real.dist_eq] at ht₀ hs₀
  have hs₁ : |gridTime a r s - t| ≤ δ :=
    (abs_sub_le _ s _).trans ((add_le_add hs₀.le hst.le).trans_eq (add_halves _))
  refine grid_error (u := fun n => euler V F a r n x) a r (tick a r s) (tick a r t)
    (A := A) (C := ε) fun n hn => ?_
  have hmem := uIcc_subset_Icc (gridTime_mem hr'.1 ht) (gridTime_mem hr'.1 hs) hn
  exact he n hmem.2 (between_nearby ht₀.le hs₁ hn)

/-- Linear step of §3.1. The hypotheses hold for the spatially smooth
columns of the cut-off diffusion and the inhomogeneity in (3.3).
The statement also applies to a singleton time interval. -/
theorem exists_solution (a b : ℝ) (V : Fin 3 → ℝ → Phase → Phase) (F : ℝ → Phase → ℝ)
    (hV : ∀ i, SpatiallySmooth a b (V i)) (hF : SpatiallySmooth a b F)
    (K : Set Phase) (hK : IsCompact K)
    (hs : ∀ t ∈ Icc a b, ∀ x ∉ K, F t x = 0 ∧ ∀ i, V i t x = 0) :
    ∃ U : ℝ → Phase → ℝ, SpatiallySmooth a b U ∧ (∀ x, U a x = 0) ∧
      (∀ t ∈ Icc a b, ∀ x ∉ K, U t x = 0) ∧
      ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x)
        (diffusion (fun i => V i t x) (U t) x + F t x) (Icc a b) t := by
  let c := Controlled.ofCompact hV hF K hK hs
  exact ⟨evolution V F a, c.evolution_smooth, evolution_initial V F a,
    fun _ ht x hx => c.evolution_zero ht x hx, fun _ ht x => c.evolution_equation ht x⟩

end Landau.Linear
