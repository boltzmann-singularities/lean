module

public import BoltzmannBlowup.Fluid.Lift.Finite
public import BoltzmannBlowup.Fluid.Lift.SpatialDensity

/-!
# Finite interpolation of a continuous trajectory

The finite time approximation in §3, `sec:inverse`, `eq:net`, uses
a smooth partition on the fixed time window. We normalise finitely many
bumps on that window, multiplying first by the cut-off χ. The coefficients
are then smooth on all of ℝ, even where their common denominator vanishes.
The main result is `interpolate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

/-- The fixed closed time window in the profile hypothesis. -/
def window : Set ℝ := Icc (1/4) 4

/-- Smooth solenoidal spatial slices and continuity in the X norm. -/
structure Trajectory (W : Field) : Prop where
  /-- Membership on the time window. -/
  mem : ∀ s ∈ window, MemX (W s)
  /-- Vanishing spatial divergence. -/
  free : ∀ s ∈ window, solenoidal (W s)
  /-- Strong continuity on the closed interval. -/
  cont : ∀ s ∈ window, Tendsto (fun t => xNorm (W t - W s)) (𝓝[window] s) (𝓝 0)

variable {W : Field} {η : ℝ}

private theorem local_spectrum (hW : Trajectory W) (hη : 0 < η) (x : window) :
    ∃ v : Spectrum, ∃ b : ContDiffBump (x:ℝ), ∀ t ∈ window, b t ≠ 0 →
      xNorm (v.field - W t) ≤ η := by
  have hhalf := half_pos hη
  obtain ⟨v, hv⟩ := spatial_density (W x) (hW.mem _ x.prop) (hW.free _ x.prop) _ hhalf
  have he : {t | xNorm (W t - W x) < η / 2} ∈ 𝓝[window] (x:ℝ) :=
    (hW.cont _ x.prop).eventually (gt_mem_nhds hhalf)
  obtain ⟨r, hr, h⟩ := mem_nhdsWithin_iff.mp he
  let b : ContDiffBump (x:ℝ) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨v, b, fun t ht hb => ?_⟩
  rw [← Function.mem_support, b.support_eq] at hb
  have hg : xNorm (W t - W x) < η / 2 := h ⟨hb, ht⟩
  refine (xNorm_triangle v.mem (hW.mem _ x.prop) (hW.mem _ ht)).trans ?_
  rw [xNorm_sub_comm (W x)]
  linarith

private theorem spectrum_cover (hW : Trajectory W) (hη : 0 < η) :
    ∃ (S : Finset window) (v : window → Spectrum) (b : window → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (b i)) ∧ (∀ i t, 0 ≤ b i t) ∧
      (∀ t ∈ window, 0 < ∑ i ∈ S, b i t) ∧
      ∀ i, ∀ t ∈ window, b i t ≠ 0 → xNorm ((v i).field - W t) ≤ η := by
  choose v b h using local_spectrum hW hη
  let U := fun i : window => ball (i:ℝ) (b i).rOut
  have hcov : window ⊆ ⋃ i, U i := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t,ht⟩, mem_ball_self (b ⟨t,ht⟩).rOut_pos⟩
  have hk : IsCompact window := isCompact_Icc
  obtain ⟨S, hS⟩ := hk.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  refine ⟨S, v, fun i => ⇑(b i), fun i => (b i).contDiff,
    fun i _ => (b i).nonneg, ?_, h⟩
  intro t ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hS ht)
  obtain ⟨hi',hU⟩ := mem_iUnion.mp hi
  exact Finset.sum_pos' (fun i _ => (b i).nonneg) ⟨i, hi', (b i).pos_of_mem_ball hU⟩

private theorem coefficients {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ s, s ∉ window → χ s = 0)
    {S : Finset window} {b : window → ℝ → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hn : ∀ i t, 0 ≤ b i t)
    (hp : ∀ t ∈ window, 0 < ∑ i ∈ S, b i t) :
    ∃ a : window → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (a i)) ∧
      (∀ i, HasCompactSupport (a i)) ∧ (∀ i t, a i t ≠ 0 → b i t ≠ 0) ∧
      (∀ t, t ∉ window → ∀ i, a i t = 0) ∧
      (∀ t ∈ window, ∑ i ∈ S, a i t = χ t) ∧
      (∀ t ∈ window, ∑ i ∈ S, |a i t| = |χ t|) := by
  let D := fun t => ∑ i ∈ S, b i t
  let a := fun i t => χ t * b i t / D t
  have hD : ContDiff ℝ ∞ D := by unfold D; fun_prop
  have ha (t : ℝ) (ht : t ∉ window) (i : window) : a i t = 0 := by simp [a, hzero t ht]
  refine ⟨a, ?_, ?_, ?_, ha, ?_, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ window
    · exact (hχ.mul (hb i)).contDiffAt.div hD.contDiffAt (hp t ht).ne'
    · have ho : IsOpen windowᶜ := isClosed_Icc.isOpen_compl
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds ht] with x hx using ha x hx i
  · intro i
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact window from isCompact_Icc)
    intro t ht
    by_contra hn
    exact ht (ha t hn i)
  · intro i t ht h
    exact ht (by simp [a, h])
  · intro t ht
    simp only [a, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (hp t ht).ne'
  · intro t ht
    have hD' : 0 < D t := hp t ht
    simp only [a, abs_div, abs_mul, abs_of_pos hD', abs_of_nonneg (hn _ t),
      ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (hp t ht).ne'

/-- Uniform interpolation by a finite mixture with smooth compact time coefficients. -/
theorem interpolate (hW : Trajectory W) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ s, s ∉ window → χ s = 0) (hη : 0 < η) :
    ∃ (S : Finset window) (v : window → Spectrum) (a : window → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i, HasCompactSupport (a i)) ∧
      ∀ s, xNorm ((∑ i ∈ S, a i s • (v i).field) - χ s • W s) ≤ |χ s| * η := by
  obtain ⟨S, v, b, hb, hn, hp, hu⟩ := spectrum_cover hW hη
  obtain ⟨a, had, hac, has, haz, ha, ha'⟩ := coefficients hχ hzero hb hn hp
  refine ⟨S,v,a,had,hac,fun s => ?_⟩
  by_cases hs : s ∈ window
  · have he : (∑ i ∈ S, a i s • (v i).field) - χ s • W s =
        ∑ i ∈ S, a i s • ((v i).field - W s) := by
      rw [← ha s hs, Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => (smul_sub _ _ _).symm
    rw [he, ← ha' s hs, Finset.sum_mul]
    refine (finite_norm S _ (fun i => ((v i).mem.sub (hW.mem _ hs)).smul (a i s))).2.trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [xNorm_smul _ ((v i).mem.sub (hW.mem _ hs))]
    by_cases hn' : a i s = 0
    · simp [hn']
    · exact mul_le_mul_of_nonneg_left (hu i s hs (has i s hn')) (abs_nonneg _)
  · simp [haz s hs, hzero s hs, xNorm_zero]

end BoltzmannBlowup.Fluid.Lift
