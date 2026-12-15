module

public import BoltzmannBlowup.Fluid.LerayMicro.Moment
public import BoltzmannBlowup.Fluid.LerayEntropy.SpaceTime

/-!
# The endpoint pairing on a bounded observation region

For Remark 4 (`sec:conclude`), smooth compact spatial tests allow
estimates on the cutoff moments to pass from a ball to the entire
space. The same argument works for estimates on a space-time box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.MomentBalance

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy Source
open Pressure (D)

/-- A bounded test vanishing outside a known ball. -/
structure Local (ψ : Vel → ℝ) (R B : ℝ) : Prop where
  /-- Positive radius. -/
  radius : 0 < R
  /-- Positive bound. -/
  pos : 0 < B
  /-- Measurable test. -/
  meas : Measurable ψ
  /-- Pointwise bound. -/
  bound : ∀ x, |ψ x| ≤ B
  /-- Support on the ball. -/
  outside : ∀ x ∉ Metric.closedBall (0:Vel) R, ψ x = 0

variable {W ψ : Vel → ℝ} {R B U C t : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas}

/-- Compact kernels supply a fixed ball and a uniform bound. -/
theorem localise (hs : Korn.Kernel ψ) : ∃ R B, Local ψ R B := by
  obtain ⟨r,hr⟩ := hs.compact.isCompact.isBounded.subset_closedBall (0:Vel)
  obtain ⟨B,hB,hb⟩ := hs.bound_abs
  refine ⟨max 1 r,B,by positivity,hB,hs.smooth.continuous.measurable,hb,?_⟩
  intro x hx
  by_contra hn
  exact hx (Metric.closedBall_subset_closedBall (le_max_right _ _)
    (hr (subset_tsupport ψ (show x ∈ Function.support ψ from hn))))

/-- Multiplying an integrable function on a region by a bounded
test which vanishes off that region. -/
theorem local_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {s : Set X} (hs : MeasurableSet s)
    (hg : Measurable g) (hz : ∀ x ∉ s, g x = 0) (hb : ∀ x, |g x| ≤ B)
    (hi : Integrable f (μ.restrict s)) :
    Integrable (fun x => g x * f x) μ ∧
    (∫ x, |g x * f x| ∂μ) ≤ B * ∫ x, |f x| ∂μ.restrict s := by
  have hm : Integrable (fun x => g x * f x) (μ.restrict s) :=
    hi.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hb)
  constructor
  · refine ((integrable_indicator_iff hs).mpr hm).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx,hz x hx]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := s) (fun x hx => by simp [hz x hx]),← integral_const_mul]
    exact integral_mono hm.abs (hi.abs.const_mul _) fun x => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

/-- Spatial localisation of a first moment. -/
theorem Local.slice (hs : Local ψ R B) {f : Vel → ℝ} (hi : Integrable f (BV R)) :
    Integrable (fun x => ψ x * f x) ∧
    (∫ x, |ψ x * f x|) ≤ B * ∫ x, |f x| ∂BV R :=
  local_bound measurableSet_closedBall hs.meas hs.outside hs.bound hi

/-- Localisation on a time slab, with the same constant as on a slice. -/
theorem Local.slab (hs : Local ψ R B) {f : ST → ℝ} (hi : Integrable f (box U R)) :
    Integrable (fun z => ψ z.2 * f z) (LerayAveraging.slab U) ∧
    (∫ z, |ψ z.2 * f z| ∂LerayAveraging.slab U) ≤ B * ∫ z, |f z| ∂box U R := by
  have he : box U R = (LerayAveraging.slab U).restrict
      (univ ×ˢ Metric.closedBall (0:Vel) R) := by
    rw [box,LerayAveraging.slab,BV,← Measure.prod_restrict,Measure.restrict_univ]
  rw [he] at hi ⊢
  refine local_bound (MeasurableSet.univ.prod measurableSet_closedBall)
    (hs.meas.comp measurable_snd) (fun z hz => hs.outside z.2 ?_) (fun z => hs.bound z.2) hi
  exact fun hh => hz ⟨trivial,hh⟩

/-- Uniform endpoint approximation under one compact spatial test. -/
theorem trace_error (h : LerayEntropy.Family e F C)
    (hw : W = Dynamic.energy ∨ ∃ j, W = coord j) (hs : Korn.Kernel ψ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n t, 0 ≤ t →
      |(∫ x, ψ x * moment (e n) (F n) W (t,x)) -
        ∫ x, (∫ v, 2 * sqrtM v * fluct (e n) (F n) t x v * W v) * ψ x| ≤ δ n := by
  obtain ⟨R,B,hb⟩ := localise hs
  obtain ⟨δ,hδ,_,hd⟩ := h.moment hw hb.radius.le
  obtain ⟨_,_,hh⟩ := Endpoint.linear_energy h (mode hw).growth
  refine ⟨fun n => B*δ n,by simpa only [mul_zero] using hδ.const_mul B,fun n t ht => ?_⟩
  let L := Endpoint.linear W (fluct (e n) (F n)) t
  let m := fun x => moment (e n) (F n) W (t,x)
  have hi : Integrable m (BV R) := (hd n t ht).1
  have hj : Integrable L (BV R) :=
    ((hh n t ht).memLp.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hm := (hb.slice hi).1
  have hl : Integrable (fun x => L x * ψ x) := (hh n t ht).memLp.integrable_mul hs.memLp
  change |(∫ x, ψ x * m x) - ∫ x, L x * ψ x| ≤ _
  rw [← integral_sub hm hl,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he (x : Vel) : ‖ψ x * m x - L x * ψ x‖ = |ψ x * (m x - L x)| := by
    rw [Real.norm_eq_abs,mul_sub,mul_comm (L x)]
  simp only [he]
  exact (hb.slice (hi.sub hj)).2.trans
    (mul_le_mul_of_nonneg_left (hd n t ht).2 hb.pos.le)

end BoltzmannBlowup.Fluid.LerayMicro.MomentBalance
