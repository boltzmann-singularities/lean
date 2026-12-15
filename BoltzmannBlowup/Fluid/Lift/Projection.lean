module

public import BoltzmannBlowup.Fluid.Lift.Separated

/-!
# Band cut-off and transverse projection

For the spatial approximation in §3, `sec:inverse`, `eq:net`, we first
approximate by smooth compactly supported functions in physical space.
Their transforms are already smooth. The operator `project` removes low and
high frequencies and projects onto the plane perpendicular to k. Its
values are spectra suitable for the separated lift.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

/-- Smooth frequency cut-off equal to one on an expanding annulus. -/
def bandCut (R : ℝ) (k : Vel) : ℝ := spatialCut R k * (1 - spatialCut R⁻¹ k)

/-- Smoothness of the frequency cut-off. -/
theorem bandCut_smooth (R : ℝ) : ContDiff ℝ ∞ (bandCut R) :=
  (spatialCut_smooth R).mul (contDiff_const.sub (spatialCut_smooth R⁻¹))

/-- The frequency cut-off is compactly supported. -/
theorem bandCut_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (bandCut R) :=
  (spatialCut_compact hR).mul_right

/-- Pointwise bounds on the cut-off. -/
theorem bandCut_bounds (R : ℝ) (k : Vel) : 0 ≤ bandCut R k ∧ bandCut R k ≤ 1 := by
  have ha : 0 ≤ spatialCut R k := unitCut.nonneg
  have hb : spatialCut R k ≤ 1 := unitCut.le_one
  have hc : 0 ≤ spatialCut R⁻¹ k := unitCut.nonneg
  have hd : spatialCut R⁻¹ k ≤ 1 := unitCut.le_one
  exact ⟨mul_nonneg ha (sub_nonneg.mpr hd),
    (mul_le_of_le_one_right ha (sub_le_self _ hc)).trans hb⟩

/-- Low frequencies are removed. -/
theorem bandCut_zero {R : ℝ} {k : Vel} (hk : ‖k‖ < R⁻¹) : bandCut R k = 0 := by
  rw [bandCut, spatialCut_one hk, sub_self, mul_zero]

/-- At every nonzero frequency the cut-off eventually equals one. -/
theorem bandCut_eventually {k : Vel} (hk : k ≠ 0) :
    ∀ᶠ R in atTop, bandCut R k = 1 := by
  have hp := norm_pos_iff.mpr hk
  filter_upwards [eventually_gt_atTop ‖k‖, eventually_ge_atTop (2 / ‖k‖)] with R hR h
  have hz : spatialCut R⁻¹ k = 0 := by
    apply unitCut.zero_of_le_dist
    rw [dist_zero_right, inv_inv, norm_smul_of_nonneg (hp.trans hR).le]
    exact (div_le_iff₀ hp).mp h
  rw [bandCut, spatialCut_one hR, hz, sub_zero, one_mul]

/-- Orthogonal projection of a complex amplitude at a real spatial frequency. -/
def projectedMode (u : Triple) (R : ℝ) (j : Fin 3) (k : Vel) : ℂ :=
  bandCut R k • (u j k - (k j / ‖k‖^2) • contraction u k)

/-- Each projected coordinate is smooth everywhere, with a neighbourhood of zero removed. -/
theorem projectedMode_smooth (u : Triple) {R : ℝ} (hR : 0 < R) (j : Fin 3) :
    ContDiff ℝ ∞ (projectedMode u R j) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun k : Vel => k i) :=
    (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).contDiff
  have hd : ContDiff ℝ ∞ (contraction u) := by
    have hcast (i : Fin 3) : ContDiff ℝ ∞ (fun k : Vel => (k i : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hc i)
    unfold contraction
    fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:Vel) (inv_pos.mpr hR)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp [projectedMode, bandCut_zero hx]
  · have ht : ContDiffAt ℝ ∞ (fun x : Vel => x j / ‖x‖^2) k :=
      (hc j).contDiffAt.div (contDiffAt_id.norm_sq ℝ) (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))
    exact (bandCut_smooth R).contDiffAt.smul
      (((u j).smooth ⊤).contDiffAt.sub (ht.smul hd.contDiffAt))

/-- The upper cut-off makes each projected coordinate compactly supported. -/
theorem projectedMode_compact (u : Triple) {R : ℝ} (hR : 0 < R) (j : Fin 3) :
    HasCompactSupport (projectedMode u R j) :=
  (bandCut_compact hR).smul_right

/-- Cancellation of the longitudinal Fourier component by the projection. -/
theorem projection_orthogonal (u : Triple) (R : ℝ) (k : Vel) :
    ∑ j, (k j : ℂ) * projectedMode u R j k = 0 := by
  by_cases hk : k = 0
  · subst k; simp
  have he : ∑ j, (k j : ℂ) * ((k j / ‖k‖^2 : ℝ) : ℂ) = 1 := by
    have hr : ∑ j, k j * (k j / ‖k‖^2) = 1 := by
      simp_rw [← mul_div_assoc, ← sq]
      rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
        div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
    exact_mod_cast hr
  calc
    _ = (bandCut R k : ℂ) * (contraction u k -
          (∑ j, (k j : ℂ) * ((k j / ‖k‖^2 : ℝ) : ℂ)) * contraction u k) := by
        rw [Finset.sum_mul, show contraction u k = ∑ j, (k j : ℂ) * u j k from rfl,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [projectedMode, Complex.real_smul, contraction]
        ring
    _ = 0 := by rw [he, one_mul, sub_self, mul_zero]

/-- The compact, separated, divergence-free spectrum used to approximate a spatial slice. -/
def project (u : Triple) {R : ℝ} (hR : 0 < R) : Spectrum where
  modes j := (projectedMode_compact u hR j).toSchwartzMap (projectedMode_smooth u hR j)
  radius := R⁻¹
  pos := inv_pos.mpr hR
  lower j k hk := by
    by_contra! h
    apply hk
    change projectedMode u R j k = 0
    rw [projectedMode, bandCut_zero h, zero_smul]
  compact := projectedMode_compact u hR
  orthogonal := projection_orthogonal u R

/-- The projection operator pointwise. -/
theorem project_apply (u : Triple) {R : ℝ} (hR : 0 < R) (j : Fin 3) (k : Vel) :
    (project u hR).modes j k = projectedMode u R j k := rfl

end BoltzmannBlowup.Fluid.Lift
