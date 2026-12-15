module

public import BoltzmannBlowup.Fluid.Hydro.Space
public import BoltzmannBlowup.Fluid.Space.Rescale
public import BoltzmannBlowup.Fluid.Space.Paths

/-!
# Continuity of trajectories on closed intervals

For each compact interval before the singularity in `eq:NS`, every
spatial derivative is continuous in L². This yields continuity in X,
including for varying positive scales in `eq:profile`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Regular

variable {ν S T t b s : ℝ} {u : Field} {p f : ℝ → Vel → ℝ}

/-- Strong time continuity in every spatial Sobolev order, component by component. -/
theorem HydroComponent.sobolev_continuous (h : HydroComponent S f) (ht : t ∈ Icc 0 S)
    (l : List (Fin 3)) :
    Tendsto (fun r => (eLpNorm (xDeriv l (f r) - xDeriv l (f t)) 2 volume).toReal)
      (𝓝[Icc 0 S] t) (𝓝 0) := by
  obtain ⟨G,hG,hG'⟩ := h.envelope (ht.1.trans ht.2) l
  refine tendsto_real_eLpNorm_zero (by norm_num) (by norm_num) (hG.add hG) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((h.memLp_two hr l).sub (h.memLp_two ht l)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine ae_of_all _ fun x => ?_
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (hG' r hr x) (hG' t ht x)).trans (le_abs_self _))
  · refine ae_of_all _ fun x => ?_
    have ht' := (h.time_cont l x t ht).tendsto.sub_const (xDeriv l (f t) x)
    rwa [sub_self] at ht'

/-- One column of the velocity gradient varies continuously in space-time. -/
theorem NavierStokes.column_continuous (h : NavierStokes ν S u p) (j : Fin 3) :
    ContinuousOn (fun z : ℝ × Vel => spatialDerivative j (u z.1) z.2)
      (Icc 0 S ×ˢ univ) := by
  apply continuousOn_vel
  intro i
  exact ((h.velocity i).continuous [j]).congr fun z hz =>
    component_spatialDerivative ((h.smooth hz.1).differentiable (by simp)) i j z.2

/-- Time continuity in X including the endpoints. -/
theorem NavierStokes.xLimit (h : NavierStokes ν S u p) (ht : t ∈ Icc 0 S) :
    XLimit u (𝓝[Icc 0 S] t) (u t) := by
  refine xLimit_of_dominated (h.memX ht)
    (eventually_mem_nhdsWithin.mono fun _ hr => h.memX hr) ?_ ?_
  · intro j
    choose G hG hG' using fun i => (h.velocity i).envelope (ht.1.trans ht.2) [j]
    refine ⟨_, memLp_finsetSum Finset.univ (f := G) (fun i _ => hG i), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr x
    refine (norm_le_axis_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [component_spatialDerivative ((h.smooth hr).differentiable (by simp))]
    exact hG' i r hr x
  · intro i x
    have hc : ContinuousOn (fun s => spatialDerivative i (u s) x) (Icc 0 S) :=
      (h.column_continuous i).comp (f := fun s => (s,x)) (by fun_prop)
        (fun _ hs => ⟨hs,trivial⟩)
    exact hc _ ht

/-- The X limit of a smooth trajectory at any time within its lifespan. -/
theorem StrongFlow.xLimit (h : StrongFlow ν T u) (ht : t ∈ Ico 0 T) :
    XLimit u (𝓝[Ico 0 T] t) (u t) := by
  obtain ⟨S, hS, p, hp⟩ := h.slab ht
  refine (hp.xLimit ⟨ht.1,hS.1.le⟩).comp (a := id) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hS.1)]
    with r hr hr' using ⟨hr.1,le_of_lt hr'⟩

/-- Closed range including the largest scale, where the path reaches the initial datum. -/
theorem profile_time_closed (hb : 0 < b) (hb' : b ≤ Real.sqrt T / 2)
    (hs : s ∈ profileWindow) : T-b^2*s ∈ Ico 0 T := by
  have hT : 0 ≤ T := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at hb'
    linarith
  constructor
  · have H := sq_le_sq₀ (show 0 ≤ 2*b by positivity) (Real.sqrt_nonneg T)
    have hh := H.mpr (by linarith)
    rw [Real.sq_sqrt hT] at hh
    nlinarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg b)]
  · exact sub_lt_self _ (mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) hs.1))

/-- Continuity for an arbitrary positive limiting scale. -/
theorem StrongFlow.path_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {r σ : α → ℝ} (h : StrongFlow ν T u)
    (hb : 0 < b) (hb' : b ≤ Real.sqrt T / 2) (hs : s ∈ profileWindow)
    (hr : Tendsto r l (𝓝 b)) (hσ : Tendsto σ l (𝓝 s))
    (hr' : ∀ᶠ a in l, r a ∈ scaleRange T) (hσ' : ∀ᶠ a in l, σ a ∈ profileWindow) :
    XLimit (fun a => profilePath T u (r a) (σ a)) l (profilePath T u b s) := by
  have ht := h.xLimit (profile_time_closed hb hb' hs)
  refine (ht.comp (a := fun a => T - r a ^ 2 * σ a) ?_).rescale hr hb
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.sub ((hr.pow 2).mul hσ), ?_⟩
  filter_upwards [hr',hσ'] with a ha ha' using profile_time ha ha'

/-- Continuity of a single rescaled path in the profile hypothesis. -/
theorem StrongFlow.path_continuous (h : StrongFlow ν T u) (hb : b ∈ scaleRange T)
    (hs : s ∈ profileWindow) :
    Tendsto (fun t => xNorm (profilePath T u b t - profilePath T u b s))
      (𝓝[profileWindow] s) (𝓝 0) :=
  (h.path_limit hb.1 hb.2.le hs tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (.of_forall fun _ => hb)
    eventually_mem_nhdsWithin).tendsto

end BoltzmannBlowup.Fluid
