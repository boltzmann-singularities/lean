module

public import BoltzmannBlowup.Fluid.Profile

/-!
# Boundedness of the rescaled trajectories

The compactness in `eq:profile` implies an upper bound on all gradients
in the rescaled window. The estimate will be used in `eq:match`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {T r s : ℝ} {u : Field}

/-- The time in a rescaled path belongs to the interval of existence. -/
theorem profile_time (hr : r ∈ scaleRange T) (hs : s ∈ profileWindow) :
    T - r ^ 2 * s ∈ Ico 0 T := by
  obtain ⟨hr,hsq⟩ := hr
  obtain ⟨hlo,hhi⟩ := hs
  have hT := Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt T)
  have ha : 4 * r ^ 2 ≤ T := by
    nlinarith only [Real.sq_sqrt hT.le,
      pow_le_pow_left₀ (show 0 ≤ 2*r by positivity) (by linarith : 2*r ≤ Real.sqrt T) 2]
  have hpos : 0 < s := by linarith
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hhi (sq_nonneg _)).trans (by linarith)),
    sub_lt_self T (by positivity)⟩

/-- A rescaled slice is again in X. -/
theorem Profile.path_mem (hu : Profile T u) (hr : r ∈ scaleRange T) (hs : s ∈ profileWindow) :
    MemX (profilePath T u r s) :=
  (hu.mem _ (profile_time hr hs)).rescale hr.1

/-- Spatial rescaling preserves the divergence constraint. -/
theorem solenoidal_rescale {v : Vel → Vel} (hv : MemX v) (hd : solenoidal v) (r : ℝ) :
    solenoidal (rescale r v) := by
  intro x
  simp only [spatialDerivative_rescale _ hv.differentiable, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hd (r • x), mul_zero]

/-- Each trajectory consists of solenoidal fields. -/
theorem Profile.path_div (hu : Profile T u) (hr : r ∈ scaleRange T) (hs : s ∈ profileWindow) :
    solenoidal (profilePath T u r s) :=
  solenoidal_rescale (hu.mem _ (profile_time hr hs)) (hu.div _ (profile_time hr hs)) r

/-- A continuous trajectory has continuous norm. -/
theorem Profile.path_norm_continuous (hu : Profile T u) (hr : r ∈ scaleRange T) :
    ContinuousOn (fun s => xNorm (profilePath T u r s)) profileWindow := by
  intro s hs
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, (hu.continuous r hr s hs).eventually (gt_mem_nhds hδ)]
    with t ht hb
  rw [Real.dist_eq]
  exact (xNorm_sub_bound (hu.path_mem hr ht) (hu.path_mem hr hs)).trans_lt hb

/-- Uniform upper bound supplied by (H). -/
theorem Profile.norm_bound (hu : Profile T u) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ scaleRange T, ∀ s ∈ profileWindow,
      xNorm (profilePath T u r s) ≤ C := by
  obtain ⟨R,hR,hnet⟩ := hu.net 1 zero_lt_one
  have hb (a : ℝ) (ha : a ∈ R) :
      ∃ B : ℝ, ∀ s ∈ profileWindow, xNorm (profilePath T u a s) ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (hu.path_norm_continuous (hR a ha))
    exact ⟨B, fun s hs => hB (mem_image_of_mem _ hs)⟩
  choose! B hB using hb
  obtain ⟨M,hM⟩ := (R.finite_toSet.image B).bddAbove
  refine ⟨1 + |M|, by positivity, fun r hr s hs => ?_⟩
  obtain ⟨a,ha,hab⟩ := hnet r hr
  have hh : B a ≤ M := hM (mem_image_of_mem B ha)
  have hv := xNorm_sub_bound (hu.path_mem hr hs) (hu.path_mem (hR a ha) hs)
  linarith only [(le_abs_self _).trans hv, hab s hs, hB a ha s hs, hh, le_abs_self M]

/-- The focusing scale eventually lies in the allowed range. -/
theorem eventually_ell_mem (hT : 0 < T) : ∀ᶠ t in 𝓝[<] T, ell T t ∈ scaleRange T := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show 3*T/4 < T by linarith))] with t ht ht'
  change t < T at ht
  change 3*T/4 < t at ht'
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  exact ⟨hs, by
    unfold ell
    nlinarith [Real.sq_sqrt hT.le, Real.sq_sqrt (sub_nonneg.mpr ht.le), Real.sqrt_pos.mpr hT]⟩

/-- Recover the centred rescaling from the path at rescaled time one. -/
theorem profilePath_one (u : Field) (ht : s ≤ T) :
    profilePath T u (ell T s) 1 = rescale (ell T s) (u s) := by
  unfold profilePath ell
  rw [Real.sq_sqrt (sub_nonneg.mpr ht), mul_one, sub_sub_cancel]

end BoltzmannBlowup.Fluid
