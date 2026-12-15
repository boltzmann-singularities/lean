module

public import BoltzmannBlowup.Fluid.LerayFlight.Acoustic

/-!
# Smooth radial tests supported away from the centre

The acoustic tests for Remark 4 (`sec:conclude`) are supported in
translates of an annulus. Smoothness through the centre follows from
the hole in the support, so division by powers of the radius is harmless.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Metric

/-- A scalar radial profile on the real line, with positive inner radius. -/
structure Annular (a b : ℝ) (g : ℝ → ℝ) : Prop where
  /-- Inner radius. -/
  pos : 0 < a
  /-- Ordered radii. -/
  order : a ≤ b
  /-- Smooth on the line. -/
  smooth : ContDiff ℝ ∞ g
  /-- Support on the given interval. -/
  support : Function.support g ⊆ Icc a b

variable {a b : ℝ} {f g : ℝ → ℝ} {r : ℝ}

namespace Annular

/-- Compactly supported on the line. -/
theorem compact (h : Annular a b g) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc h.support

/-- The profile is zero outside its interval. -/
theorem vanish (h : Annular a b g) (hr : r ∉ Icc a b) : g r = 0 :=
  not_ne_iff.mp fun hn => hr (h.support hn)

/-- Profiles vanish on a neighbourhood of zero. -/
theorem near (h : Annular a b g) : g =ᶠ[𝓝 0] (fun _ => 0) := by
  filter_upwards [gt_mem_nhds h.pos] with r hr
  exact h.vanish fun hh => not_lt_of_ge hh.1 hr

/-- Differentiation does not enlarge the radial interval. -/
theorem diff (h : Annular a b g) : Annular a b (deriv g) :=
  ⟨h.pos,h.order,(contDiff_infty_iff_deriv.mp h.smooth).2,
    support_deriv_subset.trans (closure_minimal h.support isClosed_Icc)⟩

/-- Subtraction of two profiles in the same annulus. -/
theorem sub (hf : Annular a b f) (hg : Annular a b g) :
    Annular a b (fun r => f r - g r) := by
  refine ⟨hf.pos,hf.order,hf.smooth.sub hg.smooth,?_⟩
  intro r hr
  by_contra hh
  exact hr ((congrArg₂ (· - ·) (hf.vanish hh) (hg.vanish hh)).trans (sub_zero _))

/-- Addition of scaled profiles on a common annulus. -/
theorem add_scaled (hf : Annular a b f) (hg : Annular a b g) (d : ℝ) :
    Annular a b (fun r => f r + d * g r) := by
  refine ⟨hf.pos,hf.order,hf.smooth.add (contDiff_const.mul hg.smooth),?_⟩
  intro r hr
  by_contra hh
  apply hr
  simp only [hf.vanish hh,hg.vanish hh,mul_zero,add_zero]

/-- The profile obtained after multiplication by the radius. -/
theorem radius (h : Annular a b f) : Annular a b (fun r => r * f r) := by
  refine ⟨h.pos,h.order,contDiff_id.mul h.smooth,?_⟩
  intro r hr
  by_contra hh
  exact hr (by simp [h.vanish hh])

/-- Pointwise division by a power of the radius preserves smooth
annular support. -/
theorem divide (h : Annular a b f) (m : ℕ) : Annular a b (fun r => f r / r^m) := by
  refine ⟨h.pos,h.order,contDiff_iff_contDiffAt.mpr (fun r => ?_),?_⟩
  · by_cases hr : r = 0
    · subst r
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [h.near] with t ht
      simp [ht]
    exact h.smooth.contDiffAt.div (contDiffAt_id.pow m) (pow_ne_zero _ hr)
  · intro r hr
    by_contra hh
    exact hr (by simp [h.vanish hh])

/-- Translate a radial profile outwards. -/
theorem slide (h : Annular a b g) {d : ℝ} (hd : 0 ≤ d) :
    Annular (a+d) (b+d) (fun r => g (r-d)) := by
  refine ⟨add_pos_of_pos_of_nonneg h.pos hd,add_le_add_left h.order _,
    h.smooth.comp (contDiff_id.sub contDiff_const),?_⟩
  intro r hr
  have hh := h.support (show g (r-d) ≠ 0 from hr)
  exact ⟨le_sub_iff_add_le.mp hh.1,sub_le_iff_le_add.mp hh.2⟩

/-- Enlarge the outer radius or reduce the inner radius. -/
theorem widen {a' b' : ℝ} (h : Annular a b g) (ha' : 0 < a') (ha : a' ≤ a)
    (hb : b ≤ b') : Annular a' b' g :=
  ⟨ha',ha.trans (h.order.trans hb),h.smooth,h.support.trans (Icc_subset_Icc ha hb)⟩

/-- Annular radial profiles give admissible spatial tests centred anywhere. -/
theorem radial (h : Annular a b g) (y : Vel) : Good (fun z => g ‖z-y‖) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y b) ?_⟩
  · by_cases hz : z = y
    · subst z
      have ht : Tendsto (fun x : Vel => ‖x-y‖) (𝓝 y) (𝓝 0) := by
        simpa [ContinuousAt] using (show Continuous (fun x : Vel => ‖x-y‖) from by fun_prop).continuousAt
          (x := y)
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h.near.comp_tendsto ht)
    exact h.smooth.contDiffAt.comp z ((contDiffAt_id.sub contDiffAt_const).norm ℝ
      (sub_ne_zero.mpr hz))
  · intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (h.support (show g ‖z-y‖ ≠ 0 from hz)).2

end Annular

/-- A smooth scalar profile supported on a positive radial interval defines
a smooth compactly supported function of the distance to any centre. -/
theorem annular_good (y : Vel) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : 0 < a) (hb : a ≤ b) (hs : Function.support f ⊆ Icc a b) :
    Good (fun z => f ‖z-y‖) := (Annular.mk ha hb hf hs).radial y


end BoltzmannBlowup.Fluid.LerayFlight
