module

public import BoltzmannBlowup.Fluid.Current.VelocityLocal
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Identification in local velocity tests

The estimates in Remark 4 of `sec:conclude` have to pass to the
initial time as well as to space-time tests. We use the local L¹
comparison for bounded compactly supported tests at each time.
The main results are `GlobalFamily.initial_momentum` and
`GlobalFamily.velocity_box`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open Averaging LerayEntropy

variable {e : ℕ → ℝ} {F G : ℕ → Gas} {u : Field} {T S t : ℝ}

/-- Finiteness of local projected velocities and convergence to the
prescribed trajectory at any time strictly before the focus. -/
theorem GlobalFamily.momentum_slice (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (ht : t ∈ Ico 0 T) (R : ℝ) (j : Fin 3) :
    Tendsto (fun n => ∫ x, |momentum (fluct (e n) (G n) t x) j - u t x j| ∂BV R)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hF.velocity_local hT hu ht.2 R j (half_pos hδ)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact lt_of_le_of_lt (hn t ⟨ht.1, le_rfl⟩).2 (half_lt_self hδ)

/-- At time zero the momentum of the fluctuation has the desired
initial value when paired against any compactly supported continuous test. -/
theorem GlobalFamily.initial_momentum (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) {ψ : Vel → ℝ}
    (hs : Continuous ψ) (hp : HasCompactSupport ψ) (j : Fin 3) :
    Tendsto (fun n => ∫ x, ψ x * momentum (fluct (e n) (G n) 0 x) j)
      atTop (𝓝 (∫ x, ψ x * u 0 x j)) := by
  have ht : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨R, hR⟩ := hp.isCompact.isBounded.subset_closedBall (0:Vel)
  obtain ⟨D, hD⟩ := hp.exists_bound_of_continuous hs
  have hψ : MemLp ψ 2 volume := hs.memLp_of_hasCompactSupport hp
  have h₀ : Integrable (fun x => u 0 x j) (BV R) :=
    (show Continuous (fun x => u 0 x j) from
      (EuclideanSpace.proj j : Vel →L[ℝ] ℝ).continuous.comp (Parabolic.initial hT hu).1)
      |>.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vel) R)
  have hi : Integrable (fun x => ψ x * u 0 x j) :=
    (hs.mul ((EuclideanSpace.proj j : Vel →L[ℝ] ℝ).continuous.comp (Parabolic.initial hT hu).1))
      |>.integrable_of_hasCompactSupport hp.mul_right
  have hl := (hF.momentum_slice hT hu ht R j).const_mul D
  rw [mul_zero] at hl
  have hh : Tendsto (fun n => (∫ x, ψ x * momentum (fluct (e n) (G n) 0 x) j) -
      ∫ x, ψ x * u 0 x j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hl
    let m := fun x => momentum (fluct (e n) (G n) 0 x) j
    have hm : MemLp m 2 volume := hF.momentum_mem hT n le_rfl j
    have hj : Integrable (fun x => ψ x * m x) := hψ.integrable_mul hm
    rw [← integral_sub hj hi]
    have he (x : Vel) (hx : x ∉ Metric.closedBall (0:Vel) R) :
        ψ x * m x - ψ x * u 0 x j = 0 := by
      have hz : ψ x = 0 := by
        by_contra hne
        exact hx (hR (subset_tsupport ψ (show x ∈ Function.support ψ from hne)))
      simp [hz]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he, ← integral_const_mul]
    have hd : Integrable m (BV R) :=
      (hm.restrict _).integrable (by norm_num)
    refine norm_integral_le_of_norm_le ((hd.sub h₀).abs.const_mul D) (.of_forall fun x => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_zero] using hh.norm)

/-- Local convergence to the prescribed velocity is strong in L¹ on
every compact space-time box lying before the focus. -/
theorem GlobalFamily.velocity_box (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (hS : S ∈ Ioo 0 T) (R : ℝ) (j : Fin 3) :
    Tendsto (fun n => ∫ z, |fieldComponent (velocity (fluct (e n) (G n))) j z -
      fieldComponent u j z| ∂box S R) atTop (𝓝 0) := by
  obtain ⟨_, _, ha⟩ := hF.family hT
  obtain ⟨p, hp⟩ := hu
  have hc : Integrable (fieldComponent u j) (box S R) := by
    rw [box_eq]
    exact (((hp S hS).velocity j).continuous []).mono
      (prod_mono_right (subset_univ _)) |>.integrableOn_compact (region_compact S R)
  have hv (n : ℕ) : Integrable
      (fieldComponent (velocity (fluct (e n) (G n))) j) (box S R) := by
    have h₁ := measurePreserving_prodAssoc (volume.restrict (Icc 0 S))
      (volume : Measure Vel) (volume : Measure Vel)
    have h₂ : box S R ≤ LerayAveraging.slab S :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    have h₃ := momentum_memLp ((ha.fluct_window n hS.1.le).1.comp_measurePreserving h₁) j
    exact (h₃.mono_measure h₂).integrable (by norm_num)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let η := (δ/2)/S
  have hS' := hS.1
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hF.velocity_local hT ⟨p,hp⟩ hS.2 R j hη] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hi : Integrable (fun z => |fieldComponent (velocity (fluct (e n) (G n))) j z -
      fieldComponent u j z|) (box S R) := ((hv n).sub hc).abs
  rw [integral_prod _ hi]
  refine lt_of_le_of_lt (integral_mono_ae hi.integral_prod_left
    (integrable_const η) ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (hn t ht).2)) ?_
  rw [integral_const, smul_eq_mul]
  simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hS.1.le, η, mul_div_cancel₀ _ hS.1.ne']
  exact half_lt_self hδ

end BoltzmannBlowup.Fluid
