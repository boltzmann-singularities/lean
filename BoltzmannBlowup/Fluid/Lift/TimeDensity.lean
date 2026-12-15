module

public import BoltzmannBlowup.Fluid.Lift.Separated
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Temporal approximation by band-limited real functions

For §3, `sec:inverse`, `eq:net`, we need a uniform error with the weight
1 + s² on the entire time axis. The lemma `time_density` uses density of
compactly supported Schwartz functions in frequency space, and explicitly
checks the effect of taking the real part on Fourier support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform ComplexConjugate

namespace BoltzmannBlowup.Fluid.Lift

private theorem conjugate_fourier (f : 𝓢(ℝ,ℂ)) (ξ : ℝ) :
    𝓕 (postcompCLM Complex.conjCLE.toContinuousLinearMap f) ξ =
      conj (𝓕 f (-ξ)) := by
  rw [fourier_coe, fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [mul_neg, neg_neg, Circle.smul_def, smul_eq_mul, map_mul,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, postcompCLM_apply]
  rfl

/-- Symmetrisation preserves the temporal Fourier support in a centred interval. -/
theorem realPart_band (f : 𝓢(ℝ,ℂ)) {R : ℝ} (hf : ∀ ξ, 𝓕 f ξ ≠ 0 → |ξ| ≤ R) :
    TimeBand (realPart f) R := by
  have he : complexify (realPart f) + complexify (realPart f) =
      f + postcompCLM Complex.conjCLE.toContinuousLinearMap f := by
    apply SchwartzMap.ext
    intro s
    change ((f s).re : ℂ) + (f s).re = f s + conj (f s)
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul]
  intro ξ hξ
  by_contra h
  have hz : 𝓕 f ξ = 0 := by_contra fun hn => h (hf ξ hn)
  have hn : 𝓕 f (-ξ) = 0 := by_contra fun hn => h (by simpa only [abs_neg] using hf (-ξ) hn)
  have heq := congrArg (fun F : 𝓢(ℝ,ℂ) => 𝓕 F ξ) he
  simp only [FourierTransform.fourier_add, add_apply, conjugate_fourier, hz, hn, map_zero,
    add_zero] at heq
  apply hξ
  apply (mul_eq_zero.mp (show (2:ℂ) * 𝓕 (complexify (realPart f)) ξ = 0 by
    rw [two_mul]; exact heq)).resolve_left
  norm_num

private theorem weighted_error (f g : 𝓢(ℝ,ℂ)) (s : ℝ) :
    (1+s^2) * |(g s).re - (f s).re| ≤
      SchwartzMap.seminorm ℝ 0 0 (g-f) + SchwartzMap.seminorm ℝ 2 0 (g-f) := by
  have h : |(g s).re - (f s).re| ≤ ‖(g-f) s‖ := by
    rw [sub_apply, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have h' := norm_pow_mul_le_seminorm ℝ (g-f) 2 s
  rw [Real.norm_eq_abs, sq_abs] at h'
  rw [add_mul, one_mul]
  exact add_le_add (h.trans (norm_le_seminorm ℝ (g-f) s))
    ((mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans h')

/-- A real, smooth, compact time cut-off can be approximated on all of ℝ
with quadratic weight by a real temporal factor of finite bandwidth. -/
theorem time_density (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (δ : ℝ) (hδ : 0 < δ) : ∃ φ : TimeProfile, ∀ s, (1+s^2) * |φ.value s - a s| ≤ δ := by
  let f := complexify (hc.toSchwartzMap ha)
  have ht : Tendsto (fun g : 𝓢(ℝ,ℂ) => 𝓕⁻ g) (𝓝 (𝓕 f)) (𝓝 f) := by
    have hf : Continuous (fun g : 𝓢(ℝ,ℂ) => 𝓕⁻ g) := FourierTransform.continuous_fourierInv
    simpa only [FourierTransform.fourierInv_fourier_eq] using hf.tendsto (𝓕 f)
  have hs := ((schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds _ _).mp ht
  have h₀ := hs (0,0) (δ/2) (by positivity)
  have h₂ := hs (2,0) (δ/2) (by positivity)
  have hd := mem_closure_iff_frequently.mp (dense_hasCompactSupport (𝓕 f : 𝓢(ℝ,ℂ)))
  obtain ⟨g, hg, hg₀, hg₂⟩ := (hd.and_eventually (h₀.and h₂)).exists
  change HasCompactSupport (⇑g) at hg
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.exists_norm_le
  have hb : TimeBand (realPart (𝓕⁻ g)) R := by
    apply realPart_band
    intro ξ hξ
    rw [FourierTransform.fourier_fourierInv_eq] at hξ
    rw [← Real.norm_eq_abs]
    exact hR ξ (subset_tsupport _ (Function.mem_support.mpr hξ))
  refine ⟨⟨_, R, hb⟩, fun s => ?_⟩
  refine (weighted_error f (𝓕⁻ g) s).trans ?_
  change SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ g - f) < δ / 2 at hg₀
  change SchwartzMap.seminorm ℝ 2 0 (𝓕⁻ g - f) < δ / 2 at hg₂
  linarith

end BoltzmannBlowup.Fluid.Lift
