module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveSlices

/-!
# Joint continuity of H² evaluation in position

For §2 (`sec:regular`, `eq:approx`) the velocity L² representative is
unique once continuity in position is imposed. `X.trace_continuous`
gives joint continuity in the graph and the position, and
`Represents.velocity_bound` gives a bound on almost every slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace X

/-- Canonical velocity class at each position, with all spatial null sets removed. -/
def trace (u : X) : Vel → Velocity := (rep u).continuous_slices.choose

/-- Spatial continuity of the canonical velocity class. -/
theorem trace_spatial (u : X) : Continuous (trace u) :=
  (rep u).continuous_slices.choose_spec.1

/-- Uniform evaluation bound. -/
theorem trace_bound (u : X) (x : Vel) : ‖trace u x‖ ≤ Real.sqrt pointConstant * ‖u‖ :=
  (rep u).continuous_slices.choose_spec.2.1 x

/-- The canonical velocity class agrees with every representative almost everywhere. -/
theorem trace_ae {f : Phase → ℝ} {u : X} (h : Represents f u.val) :
    ∀ᵐ x, trace u x =ᵐ[volume] atX f x := by
  filter_upwards [(rep u).continuous_slices.choose_spec.2.2,
    Measure.ae_ae_of_ae_prod h.base_eq] with x hx he
  exact hx.trans he

/-- Any continuous assignment of velocity classes representing the given
phase-space equivalence class agrees with the canonical one everywhere. -/
theorem trace_unique {u : X} {g : Vel → Velocity} (hg : Continuous g)
    (he : ∀ᵐ x, g x =ᵐ[volume] atX (eval u) x) : g = trace u := by
  apply (hg.ae_eq_iff_eq volume (trace_spatial u)).mp
  filter_upwards [he,trace_ae (rep u)] with x hx hx'
  exact Lp.ext (hx.trans hx'.symm)

/-- Evaluation respects differences in the Sobolev space. -/
theorem trace_sub (u w : X) : trace (u-w) = trace u - trace w := by
  have he : eval (u-w) =ᵐ[phaseVolume] eval u - eval w := Lp.coeFn_sub _ _
  refine (trace_unique ((trace_spatial u).sub (trace_spatial w)) ?_).symm
  filter_upwards [trace_ae (rep u),trace_ae (rep w),Measure.ae_ae_of_ae_prod he]
    with x hx hy hz
  exact (Lp.coeFn_sub _ _).trans ((hx.sub hy).trans (EventuallyEq.symm hz))

/-- Joint continuity in the graph and the spatial point. -/
theorem trace_continuous : Continuous (fun p : X × Vel => trace p.1 p.2) := by
  refine continuous_prod_of_continuous_lipschitzWith _
    ⟨Real.sqrt pointConstant,Real.sqrt_nonneg _⟩ trace_spatial (fun x => ?_)
  apply LipschitzWith.of_dist_le_mul
  intro u w
  have h := trace_bound (u-w) x
  rw [trace_sub,Pi.sub_apply] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h

private theorem prod_comp {Y : Type} [TopologicalSpace Y]
    {f : Y × Vel → Velocity} {I : Set ℝ} {u : ℝ → Y}
    (hf : Continuous f) (h : ContinuousOn u I) :
    ContinuousOn (fun p : ℝ × Vel => f (u p.1,p.2)) (I ×ˢ univ) :=
  hf.comp_continuousOn ((h.comp (s := I ×ˢ (univ : Set Vel)) continuous_fst.continuousOn
    (fun _ hp => hp.1)).prodMk continuous_snd.continuousOn)

/-- Any strongly continuous H² path gives jointly continuous L² velocity slices. -/
theorem trace_path {I : Set ℝ} {u : ℝ → X} (h : ContinuousOn u I) :
    ContinuousOn (fun p : ℝ × Vel => trace (u p.1) p.2) (I ×ˢ univ) :=
  prod_comp trace_continuous h

end X

/-- The energy of the velocity slice is controlled by the H² norm almost everywhere. -/
theorem Represents.velocity_bound {f : Phase → ℝ} {U : Data} (hf : Represents f U) :
    ∀ᵐ x, SquareBound volume (atX f x) (pointConstant * ‖U‖^2) := by
  obtain ⟨g,_,hb,he⟩ := hf.continuous_slices
  filter_upwards [he,hf.square.atX_ae] with x hx hs
  have hn := pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  rw [mul_pow,Real.sq_sqrt pointConstant_nonneg] at hn
  have he' : g x = hs.memLp.toLp _ := Lp.ext (hx.trans hs.memLp.coeFn_toLp.symm)
  rw [he',LerayEntropy.norm_square] at hn
  exact hs.widen hn

end BoltzmannBlowup.Fluid.H2
