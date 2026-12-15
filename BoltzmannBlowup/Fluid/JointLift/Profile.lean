module

public import BoltzmannBlowup.Fluid.JointLift.Fourier

/-!
# A transverse profile with unit second moment

For the precise formula `eq:lift` of §3 choose a compact smooth
primitive in the squared transverse radius. Its integral over the
transverse plane fixes the second moment of its radial derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Plane

/-- Orthonormal coordinates in a transverse plane. -/
abbrev Disc := EuclideanSpace ℝ (Fin 2)

/-- A bump in the squared transverse radius, strictly inside (1,4). -/
def bump : ContDiffBump ((5:ℝ)/2) := ⟨1/2,1,by norm_num,by norm_num⟩

private theorem bump_region {x : ℝ} (hx : x ∈ tsupport bump) :
    3/2 ≤ x ∧ x ≤ 7/2 := by
  rw [bump.tsupport_eq,mem_closedBall,Real.dist_eq,abs_le] at hx
  change -1 ≤ x-5/2 ∧ x-5/2 ≤ 1 at hx
  constructor <;> linarith

private theorem bump_compact : HasCompactSupport (fun x : Disc => bump (‖x‖^2)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Disc) 2)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  have h := bump_region (x := ‖x‖^2) (subset_closure hx)
  nlinarith [norm_nonneg x]

private theorem bump_mass_pos : 0 < ∫ x : Disc, bump (‖x‖^2) := by
  have h : ContDiff ℝ ∞ (fun x : Disc => bump (‖x‖^2)) := bump.contDiff.comp (contDiff_id (E := Disc) |>.norm_sq ℝ)
  refine h.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := EuclideanSpace.single 0 (3/2:ℝ)) bump_compact (fun _ => bump.nonneg) ?_
  exact (bump.pos_of_mem_ball (by norm_num [bump,mem_ball,Real.dist_eq])).ne'

/-- Radial primitive normalised by its plane integral. -/
def window (q : ℝ) := bump q / ∫ x : Disc, bump (‖x‖^2)

/-- Smoothness of the primitive as a function of squared radius. -/
theorem window_smooth : ContDiff ℝ ∞ window := bump.contDiff.div_const _

/-- Localisation of the primitive in squared radius. -/
theorem window_region {q : ℝ} (hq : window q ≠ 0) : 3/2 ≤ q ∧ q ≤ 7/2 :=
  bump_region (subset_closure (Function.mem_support.mpr (fun h => hq (by rw [window,h,zero_div]))))

/-- The primitive is normalised in the transverse plane. -/
theorem window_integral : (∫ x : Disc, window (‖x‖^2)) = 1 := by
  simp only [window,integral_div,div_self bump_mass_pos.ne']

/-- The transverse profile in (3.1), extended by zero to negative arguments. -/
def profile (r : ℝ) := if r < 0 then (0:ℝ) else -2 * deriv window (r^2)

/-- Formula on the nonnegative radii. -/
theorem profile_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    profile r = -2 * deriv window (r^2) := ite_eq_right hr.not_gt

private theorem profile_region {r : ℝ} (h : profile r ≠ 0) : 6/5 ≤ r ∧ r ≤ 19/10 := by
  have hr : 0 ≤ r := le_of_not_gt fun hn => h (ite_eq_left hn)
  rw [profile_of_nonneg hr] at h
  have hd : deriv window (r^2) ≠ 0 := right_ne_zero_of_mul h
  have hz : tsupport window ⊆ Icc (3/2) (7/2) :=
    closure_minimal (fun _ h => window_region h) isClosed_Icc
  have ⟨h₁,h₂⟩ := hz (support_deriv_subset hd)
  constructor <;> nlinarith

/-- The closed support lies strictly between one and two. -/
theorem profile_support : tsupport profile ⊆ Ioo 1 2 := by
  have h : tsupport profile ⊆ Icc (6/5) (19/10) :=
    closure_minimal (fun _ h => profile_region h) isClosed_Icc
  exact h.trans (Icc_subset_Ioo (by norm_num) (by norm_num))

/-- Compact support of the profile. -/
theorem profile_compact : HasCompactSupport profile :=
  .of_support_subset_isCompact (isCompact_Icc (a := 6/5) (b := 19/10))
    (fun _ h => profile_region h)

/-- Smoothness including the extension through zero. -/
theorem profile_smooth : ContDiff ℝ ∞ profile := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : 0 < r
  · have hd := (ContDiff.deriv' (n := ∞) (f := window) (by simpa using window_smooth)).comp
      (contDiff_id (E := ℝ) |>.pow 2)
    exact (contDiffAt_const.mul hd.contDiffAt).congr_of_eventuallyEq
      ((lt_mem_nhds hr).mono fun _ h => profile_of_nonneg h.le)
  · have hn : r ∉ tsupport profile := fun h => hr (lt_trans zero_lt_one (profile_support h).1)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport profile).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private theorem window_gradient (x v : Disc) :
    fderiv ℝ (fun y : Disc => window (‖y‖^2)) x v =
      -profile ‖x‖ * ⟪x,v⟫ := by
  have h := ((window_smooth.differentiable (by simp)) (‖x‖^2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def] at h
  rw [h.fderiv,profile_of_nonneg (norm_nonneg _)]
  simp [two_smul]
  ring

/-- The two-dimensional second-moment normalisation in (3.1). -/
theorem profile_normalised (i : Fin 2) : (∫ x : Disc, (x i)^2 * profile ‖x‖) = 1 := by
  let L : Disc →L[ℝ] ℝ := EuclideanSpace.proj i
  let v : Disc := EuclideanSpace.single i 1
  let g := fun y : Disc => window (‖y‖^2)
  have hs : ContDiff ℝ ∞ g := window_smooth.comp (contDiff_id.norm_sq ℝ)
  have hc : HasCompactSupport g := bump_compact.comp_left
    (g := fun r => r / ∫ x : Disc, bump (‖x‖^2)) (zero_div _)
  have h₁ (x : Disc) : fderiv ℝ L x v = 1 := by rw [L.hasFDerivAt.fderiv]; simp [v,L]
  have h₂ (x : Disc) : L x * fderiv ℝ g x v = -((x i)^2 * profile ‖x‖) := by
    unfold g
    rw [window_gradient]
    simp [v,L,EuclideanSpace.inner_single_right]
    ring
  have hi : Integrable g := hs.continuous.integrable_of_hasCompactSupport hc
  have hi' : Integrable (fun x => L x * fderiv ℝ g x v) :=
    (L.continuous.mul ((hs.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        (((hc.fderiv ℝ).comp_left (g := fun D : Disc →L[ℝ] ℝ => D v) rfl).mul_left)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := L) (g := g) (v := v) (by simpa only [h₁,one_mul] using hi) hi'
    ((L.continuous.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => L.differentiableAt) (fun x _ => hs.differentiable (by simp) x)
  simpa only [h₂,h₁,one_mul,integral_neg,g,window_integral,neg_inj] using he

end Plane

end BoltzmannBlowup.Fluid.JointLift
