module

public import BoltzmannBlowup.Fluid.Averaging.Shifts
public import Mathlib.Probability.ConditionalProbability

/-!
# Smoothing by small forward translations

In Remark 4 (`sec:conclude`) the initial time is a boundary. We smooth
with the uniform probability on a small forward box. Its density is
integrable, hence the smoothed family is equicontinuous. Fubini and the
one-sided translation estimate give approximation in the local L¹ norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory

namespace BoltzmannBlowup.Fluid.Averaging

variable {μ ν : Measure ST} {g : ST → ℝ} {B δ : ℝ}

private theorem forward_probability {P : ST → Prop}
    (h : ∀ᶠ a in 𝓝 (0 : ST), 0 ≤ a.1 → P a) :
    ∃ ν : Measure ST, IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ∀ᵐ a ∂ν, P a := by
  obtain ⟨d, hd, hh⟩ := nhds_basis_closedBall.mem_iff.mp h
  have hp : 0 < volume (region d d) := by
    rw [region, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd).ne' (measure_closedBall_pos volume _ hd).ne'
  have hk := region_compact d d
  refine ⟨cond volume (region d d), cond_isProbabilityMeasure_of_finite hp.ne'
    hk.measure_lt_top.ne, cond_absolutelyContinuous, ae_cond_of_forall_mem hk.measurableSet ?_⟩
  intro a ha
  obtain ⟨ht, hx⟩ := mem_region.mp ha
  apply hh _ ht.1
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact max_le ht.2 hx

/-- Average a function against a family of displacements. -/
def smooth (ν : Measure ST) (g : ST → ℝ) (z : ST) : ℝ := ∫ a, g (z + a) ∂ν

private theorem smooth_packet [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ B) :
    Packet μ B (smooth ν g) := by
  have hp : Packet (μ.prod ν) B (fun p => g (p.1 + p.2)) :=
    .finite (hg.comp (measurable_fst.add measurable_snd)) (fun _ => hb _)
  have ha := hp.average
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at ha
  exact ha

private theorem smooth_integral [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ B)
    (hsmall : ∀ᵐ a ∂ν, (∫ z, |g (z + a) - g z| ∂μ) ≤ δ) :
    (∫ z, |smooth ν g z - g z| ∂μ) ≤ δ := by
  let D := fun p : ST × ST => g (p.1 + p.2) - g p.1
  have hm : Measurable D := (hg.comp (measurable_fst.add measurable_snd)).sub
    (hg.comp measurable_fst)
  have hd (p : ST × ST) : |D p| ≤ B + B :=
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have hi : Integrable D (μ.prod ν) := (Packet.finite hm hd).integrable
  have hg' : Packet μ B g := .finite hg hb
  have hle (z) : |smooth ν g z - g z| ≤ ∫ a, |D (z,a)| ∂ν := by
    have hz : Packet ν B (fun a => g (z + a)) :=
      .finite (hg.comp (measurable_const.add measurable_id)) (fun _ => hb _)
    have he : smooth ν g z - g z = ∫ a, D (z,a) ∂ν := by
      unfold smooth D
      dsimp only
      rw [integral_sub hz.integrable (integrable_const _)]
      simp
    rw [he]
    exact abs_integral_le_integral_abs
  refine (integral_mono (((smooth_packet (μ := μ) (ν := ν) hg hb).integrable.sub
    hg'.integrable).abs) hi.abs.integral_prod_left hle).trans ?_
  change (∫ z, ∫ a, |D (z,a)| ∂ν ∂μ) ≤ δ
  rw [← integral_prod _ hi.abs, integral_prod_symm _ hi.abs]
  exact (integral_mono_ae hi.abs.integral_prod_right
    (integrable_const δ) hsmall).trans (by simp)

private theorem smooth_uniform [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), ∀ g : ST → ℝ, Measurable g → (∀ z, |g z| ≤ B) →
      ∀ z, |smooth ν g (z + a) - smooth ν g z| ≤ δ := by
  have ht : Tendsto (fun a : ST => -a) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0 : ST))
  filter_upwards [ht.eventually (test_translate hν (div_pos hδ hB))] with a ha g hg hb z
  let u := fun y => g (z + y) / B
  have hm : Measurable u := (hg.comp (measurable_const.add measurable_id)).div_const _
  have hu (y) : |u y| ≤ 1 := by
    rw [show u y = _ from rfl, abs_div, abs_of_pos hB]
    exact (div_le_one hB).mpr (hb _)
  have he (y : ST) : u (y - -a) - u y = (g (z + a + y) - g (z + y)) / B := by
    unfold u
    rw [sub_neg_eq_add, add_comm y, add_assoc, sub_div]
  have hi (x : ST) : Integrable (fun y => g (x + y)) ν :=
    (Packet.finite (μ := ν) (u := fun y => g (x + y))
      (hg.comp (measurable_const.add measurable_id)) (fun _ => hb _)).integrable
  have hh := ha u hm hu
  simp_rw [he] at hh
  rw [integral_div, integral_sub (hi _) (hi _), abs_div, abs_of_pos hB,
    div_le_div_iff_of_pos_right hB] at hh
  exact hh

/-- An equicontinuous bounded approximation on a finite space-time measure. -/
structure Approximate (μ : Measure ST) (B δ : ℝ) (g f : ℕ → ST → ℝ) : Prop where
  /-- Uniform boundedness and integrability. -/
  packet : ∀ n, Packet μ B (f n)
  /-- Uniform continuity simultaneously in the index and the base point. -/
  uniform : ∀ η > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ST), ∀ n z, |f n (z + a) - f n z| ≤ η
  /-- A uniform integral approximation on the chosen box. -/
  near : ∀ n, (∫ z, |f n z - g n z| ∂μ) ≤ δ

/-- Uniform one-sided translation control implies approximation by equicontinuous families. -/
theorem exists_approximate [IsFiniteMeasure μ] {g : ℕ → ST → ℝ}
    (hB : 0 < B) (hg : ∀ n, Packet μ B (g n))
    (h : ∀ᶠ a in 𝓝 (0 : ST), 0 ≤ a.1 → ∀ n, (∫ z, |g n (z + a) - g n z| ∂μ) ≤ δ) :
    ∃ f, Approximate μ B δ g f := by
  obtain ⟨ν, hprob, hac, hsmall⟩ := forward_probability h
  refine ⟨fun n => smooth ν (g n), fun n => smooth_packet (hg n).measurable (hg n).bound,
    fun η hη => ?_, fun n => smooth_integral (hg n).measurable (hg n).bound ?_⟩
  · filter_upwards [smooth_uniform hac hB hη] with a ha n
    exact ha _ (hg n).measurable (hg n).bound
  exact hsmall.mono fun _ h' => h' n

end BoltzmannBlowup.Fluid.Averaging
