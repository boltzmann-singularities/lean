module

public import BoltzmannBlowup.Fluid.JointLift.Plane
public import BoltzmannBlowup.Fluid.JointLift.PartialRay
public import BoltzmannBlowup.Fluid.JointLift.Spectrum

/-!
# The compact transverse symbol

For §3, `eq:lift`, multiply the transverse expression by a smooth
outer velocity cutoff before partial inversion. On the relevant plane
k·z = ξ and for K above the threshold, the auxiliary cutoff equals one
wherever the symbol is nonzero. Hence it disappears from the formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Plane

/-- Coefficient of one transverse coordinate. -/
def factor (e w : Vel) (i : Fin 3) := profile ‖project e w‖ * project e w i

/-- The radial profile is smooth even at zero transverse projection. -/
theorem factor_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : Phase => factor p.1 p.2 i) := by
  have hp : ContDiff ℝ ∞ (fun p : Phase => project p.1 p.2) := by
    simp only [project_apply]
    exact contDiff_snd.sub ((((innerSL ℝ).contDiff.comp contDiff_fst).clm_apply contDiff_snd).smul
      contDiff_fst)
  have hd : ContDiff ℝ ∞ (deriv window) := ContDiff.deriv' (n := ∞) (by simpa using window_smooth)
  simp_rw [factor,profile_of_nonneg (norm_nonneg _)]
  exact (contDiff_const.mul (hd.comp (hp.norm_sq ℝ))).mul
    ((EuclideanSpace.proj i : Vel →L[ℝ] ℝ).contDiff.comp hp)

/-- A nonzero coefficient lies in the transverse annulus. -/
theorem factor_support {e w : Vel} {i : Fin 3} (h : factor e w i ≠ 0) :
    1 < ‖project e w‖ ∧ ‖project e w‖ < 2 :=
  profile_support (subset_closure (Function.mem_support.mpr (left_ne_zero_of_mul h)))

/-- Auxiliary velocity cutoff used only for the compact extension. -/
def outer : ContDiffBump (0 : Vel) := ⟨5/2,3,by norm_num,by norm_num⟩

/-- On the central slab the cutoff preserves all transverse coefficients. -/
theorem outer_factor {e w : Vel} (he : ‖e‖ = 1) (hw : |⟪e,w⟫| ≤ 1) (i : Fin 3) :
    outer w * factor e w i = factor e w i := by
  by_cases h : factor e w i = 0
  · simp [h]
  have hv := (factor_support h).2
  have ho : outer w = 1 := by
    apply outer.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right]
    change ‖w‖ ≤ 5/2
    have ha : ⟪e,w⟫^2 ≤ 1 := by nlinarith [sq_abs ⟪e,w⟫,abs_nonneg ⟪e,w⟫]
    nlinarith [radius he w,norm_nonneg (project e w)]
  rw [ho,one_mul]

end Plane

open Plane

namespace Spectrum

variable (u : Spectrum)

/-- The union of the three closed frequency supports. -/
def region := ⋃ i, tsupport (u.modes i)

/-- Compactness of the joint region. -/
theorem region_compact : IsCompact u.region :=
  isCompact_iUnion fun i => (u.compact i).isCompact

/-- The frequency axis does not meet the joint region. -/
theorem region_nonzero {p : Space} (hp : p ∈ u.region) : p.2 ≠ 0 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact u.away i _ hi

/-- Smooth extension of the transverse amplitude to the full frequency-velocity product. -/
def extended (q : Partial.Base) : ℂ :=
  outer q.2 • ∑ i, factor (normal q.1.2) q.2 i • u.weighted i q.1

/-- The extension vanishes away from the joint frequency support. -/
theorem extended_zero {q : Partial.Base} (hq : q.1 ∉ u.region) : u.extended q = 0 := by
  have hv (i : Fin 3) : u.modes i q.1 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hi => hq (mem_iUnion.mpr ⟨i,hi⟩)
  simp [extended,u.weighted_apply,hv]

/-- Support of the extension in frequency and in the fixed velocity shell. -/
theorem extended_support {q : Partial.Base} (hq : u.extended q ≠ 0) :
    q.1 ∈ u.region ∧ 1 ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ 3 := by
  have hp : q.1 ∈ u.region := Classical.byContradiction fun h => hq (u.extended_zero h)
  have he := normal_unit (u.region_nonzero hp)
  refine ⟨hp,?_,?_⟩
  · by_contra hl
    have hz (i : Fin 3) : factor (normal q.1.2) q.2 i = 0 := by
      by_contra hn
      have hv := (factor_support hn).1
      nlinarith [radius he q.2,norm_nonneg q.2,sq_nonneg ⟪normal q.1.2,q.2⟫]
    exact hq (by simp [extended,hz])
  · have ho : outer q.2 ≠ 0 := fun h => hq (by simp [extended,h])
    rw [← Function.mem_support,outer.support_eq,mem_ball,dist_zero_right] at ho
    exact ho.le

/-- Smoothness at the axis follows from vanishing on an open neighbourhood. -/
theorem extended_smooth : ContDiff ℝ ∞ u.extended := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases h : q.1 ∈ u.region
  · have hp : ContDiffAt ℝ ∞ (fun p : Partial.Base => p.1.2) q := by fun_prop
    have hn : ContDiffAt ℝ ∞ (fun p : Partial.Base => normal p.1.2) q :=
      ((hp.norm ℝ (u.region_nonzero h)).inv (norm_ne_zero_iff.mpr (u.region_nonzero h))).smul hp
    apply (outer.contDiff.comp contDiff_snd).contDiffAt.smul
    apply ContDiffAt.sum
    intro i _
    exact ((factor_smooth i).contDiffAt.comp q (hn.prodMk contDiffAt_snd)).smul
      (((u.weighted i).smooth ⊤).comp contDiff_fst).contDiffAt
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(u.region_compact.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds h]
      with r hr
    exact u.extended_zero hr

/-- Compact extension for partial inversion, with no dependence on K. -/
def symbol : Partial.Symbol ℂ where
  val := u.extended
  smooth := u.extended_smooth
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (u.region_compact.prod (isCompact_closedBall (0:Vel) 3))
    intro q hq
    have h := u.extended_support hq
    exact ⟨h.1,by simpa [mem_closedBall] using h.2.2⟩

/-- Direct support control on the partially inverted amplitude. -/
theorem symbol_shell : Shell u.symbol.physical :=
  u.symbol.physical_shell fun _ _ h => (u.extended_support h).2

/-- The exact transverse formula on the free transport plane. -/
theorem sample_eq {K : ℝ} (hK : u.threshold ≤ K) (k z : Vel) :
    u.symbol.sample K k z =
      ∑ i, factor (normal k) (K⁻¹ • z) i • u.weighted i (⟪k,z⟫,k) := by
  have hp := zero_lt_one.trans_le (u.one_le.trans hK)
  change outer (K⁻¹ • z) • (∑ i, factor (normal k) (K⁻¹ • z) i •
    u.weighted i (⟪k,z⟫,k)) = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : u.modes i (⟪k,z⟫,k) = 0
  · simp [u.weighted_apply,hn]
  obtain ⟨hk,h⟩ := u.central hK i _ _ hn
  have he := normal_unit (norm_pos_iff.mp hk)
  have hz : |⟪normal k,K⁻¹ • z⟫| ≤ 1 := by
    rw [normal,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
      abs_of_pos (inv_pos.mpr hk),abs_of_pos (inv_pos.mpr hp)]
    field_simp
    simpa [mul_comm] using h
  rw [smul_smul,outer_factor he hz]

end Spectrum

end BoltzmannBlowup.Fluid.JointLift
