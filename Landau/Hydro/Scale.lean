module

public import Landau.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp

/-!
# Existence and behaviour of the focusing scales

For Theorem 1 (`theo:main`), the velocity scale is the unique positive
solution of `s M D(M) = 1`. We invert the continuous, strictly increasing
map `m ↦ m D(m)` on the positive half-line. Theorems `M_spec`,
`M_strictAntiOn`, `tendsto_M` and `tendsto_ell` give the equation,
monotonicity and endpoint limits used in §4.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

/-- The logarithmic correction diverges at infinity. -/
theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (Real.exp 1) tendsto_id)

/-- The reciprocal spatial width diverges at infinity. -/
theorem tendsto_D : Tendsto D atTop atTop :=
  tendsto_id.atTop_mul_atTop₀
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_L)

/-- A positive velocity scale corresponds to a positive remaining time. -/
theorem scaleTime_pos {m : ℝ} (hm : 0 < m) : 0 < scaleTime m :=
  one_div_pos.mpr (mul_pos hm (D_pos hm))

/-- Larger velocities correspond to shorter times before focusing. -/
theorem scaleTime_strictAntiOn : StrictAntiOn scaleTime (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  exact one_div_lt_one_div_of_lt (mul_pos ha' (D_pos ha'))
    (mul_lt_mul_of_pos_of_nonneg' hab (D_strictMonoOn.monotoneOn ha'.le hb'.le hab.le)
      (D_pos ha') hb'.le)

/-- Every positive remaining time occurs at a positive velocity scale. -/
theorem scaleTime_surjOn : SurjOn scaleTime (Ioi 0) (Ioi 0) := by
  intro s hs
  have h : s⁻¹ ∈ Ioi ((0 : ℝ) * D 0) := by
    rw [zero_mul]
    exact inv_pos.mpr hs
  obtain ⟨m, hm, hms⟩ := intermediate_value_Ioi
    (continuousOn_id.mul D_continuousOn) (tendsto_id.atTop_mul_atTop₀ tendsto_D) h
  refine ⟨m, hm, ?_⟩
  change m * D m = s⁻¹ at hms
  rw [scaleTime, hms, one_div, inv_inv]

/-- The scale always takes values in the positive half-line. -/
theorem M_pos (s : ℝ) : 0 < M s :=
  (Function.invFun (fun m : Ioi (0 : ℝ) => scaleTime m) s).property

/-- The velocity scale gives back the prescribed positive time. -/
theorem scaleTime_M {s : ℝ} (hs : 0 < s) : scaleTime (M s) = s := by
  obtain ⟨m, hm, hms⟩ := scaleTime_surjOn hs
  exact Function.invFun_eq (f := fun m : Ioi (0 : ℝ) => scaleTime m) ⟨⟨m, hm⟩, hms⟩

/-- A positive velocity fixes the scale uniquely. -/
theorem M_scaleTime {m : ℝ} (hm : 0 < m) : M (scaleTime m) = m :=
  scaleTime_strictAntiOn.injOn (M_pos _) hm (scaleTime_M (scaleTime_pos hm))

/-- The equation defining the scale in Theorem 1. -/
theorem M_spec {s : ℝ} (hs : 0 < s) : s * M s * D (M s) = 1 := by
  have h := scaleTime_M hs
  rw [mul_assoc]
  exact (div_eq_iff (mul_pos (M_pos s) (D_pos (M_pos s))).ne').mp h |>.symm

/-- A positive solution of the scale equation is the velocity scale. -/
theorem M_unique {s m : ℝ} (hm : 0 < m) (h : s * m * D m = 1) : M s = m := by
  rw [mul_assoc] at h
  have he : scaleTime m = s := (div_eq_iff (mul_pos hm (D_pos hm)).ne').mpr h.symm
  rw [← he, M_scaleTime hm]

/-- Strict decrease of the velocity scale in remaining time. -/
theorem M_strictAntiOn : StrictAntiOn M (Ioi 0) := by
  intro a ha b hb hab
  apply (scaleTime_strictAntiOn.lt_iff_gt (M_pos a) (M_pos b)).mp
  rwa [scaleTime_M ha, scaleTime_M hb]

/-- Continuity of the velocity scale at every positive time. -/
theorem continuousAt_M {s : ℝ} (hs : 0 < s) : ContinuousAt M s := by
  apply M_strictAntiOn.dual_right.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hs)
  change M '' Ioi 0 ∈ 𝓝 (M s)
  apply mem_of_superset (Ioi_mem_nhds (M_pos s))
  exact fun m hm => ⟨scaleTime m, scaleTime_pos hm, M_scaleTime hm⟩

/-- The spatial scale is the reciprocal width at velocity M. -/
theorem ell_eq_inv_D {s : ℝ} (hs : 0 < s) : ell s = (D (M s))⁻¹ :=
  eq_inv_of_mul_eq_one_left (M_spec hs)

/-- The spatial scale is positive for positive remaining time. -/
theorem ell_pos {s : ℝ} (hs : 0 < s) : 0 < ell s :=
  mul_pos hs (M_pos s)

/-- The velocity scale diverges at the focus, in remaining time. -/
theorem tendsto_M : Tendsto M (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun a => ?_
  by_cases ha : 0 < a
  · filter_upwards [Ioo_mem_nhdsGT (scaleTime_pos ha)] with s hs
    rw [← M_scaleTime ha]
    exact (M_strictAntiOn hs.1 (scaleTime_pos ha) hs.2).le
  exact Eventually.of_forall fun s => (le_of_not_gt ha).trans (M_pos s).le

/-- The spatial scale shrinks to zero at the focus, in remaining time. -/
theorem tendsto_ell : Tendsto ell (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_D.comp tendsto_M).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact (ell_eq_inv_D hs).symm

/-- Approaching time one from below corresponds to s decreasing to zero. -/
theorem tendsto_remaining_time :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sub_self] using
      (show Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) from
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht

/-- Divergence of the velocity scale in physical time. -/
theorem tendsto_M_one : Tendsto (fun t : ℝ => M (1 - t)) (𝓝[<] 1) atTop :=
  tendsto_M.comp tendsto_remaining_time

/-- Decay of the spatial scale in physical time. -/
theorem tendsto_ell_one : Tendsto (fun t : ℝ => ell (1 - t)) (𝓝[<] 1) (𝓝 0) :=
  tendsto_ell.comp tendsto_remaining_time

end Landau
