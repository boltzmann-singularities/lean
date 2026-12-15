module

public import BoltzmannBlowup.Fluid.LerayMicro.Low
public import BoltzmannBlowup.Fluid.LerayMicro.Envelope
public import BoltzmannBlowup.Fluid.LerayMicro.Transfer

/-!
# Choosing the concentration parameters

For Remark 4 (`sec:conclude`), we first fix the threshold, then the
velocity ball, and then a single positive flight length. Taking the
Knudsen number to zero last removes the cost of dispersion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {K ε τ U C η s : ℝ} {F : Gas} {e : ℕ → ℝ} {G : ℕ → Gas}

/-- One threshold works for all sufficiently small Knudsen numbers.
It controls both the cost from the spectral gap and the error from
the entropy estimate. -/
theorem threshold (K U C : ℝ) (hη : 0 < η) :
    ∃ τ > (0:ℝ), (K*2) * (τ*C + (4*τ)*(U*C)) ≤ η ∧ τ*(U*C) ≤ η := by
  have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun a : ℝ => (K*2) * (a*C + (4*a)*(U*C))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_add] using
      ((hi.mul_const C).add ((hi.const_mul 4).mul_const (U*C))).const_mul (K*2)
  have hh : Tendsto (fun a : ℝ => a*(U*C)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hi.mul_const (U*C)
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧
      (K*2) * (a*C + (4*a)*(U*C)) ≤ η ∧ a*(U*C) ≤ η := by
    filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds hη),
      hh.eventually (gt_mem_nhds hη)] with a ha h₁ h₂
    exact ⟨ha,h₁.le,h₂.le⟩
  exact he.exists

/-- Bounds for the low part and the velocity profile excess, valid
on the enlarged time interval used for forward flights. -/
theorem Data.errors (h : Data ε U C F) (hk : Gap K) (hK : 0 < K) (hτ : 0 < τ)
    (he : ε^2 ≤ τ) (hl : (K*2) * (τ*C + (4*τ)*(U*C)) ≤ η)
    (ht : τ*(U*C) ≤ η) :
    (∫ p, low ε τ (fluct ε F) p ∂full U) ≤ η ∧
    (∫ p, excess (profile τ) (fluct ε F) p ∂full U) ≤ 3*η := by
  have hi := (h.low_estimate hk hK hτ).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right he h.control.nonneg)
      le_rfl) (mul_nonneg hK.le zero_le_two)).trans hl)
  exact ⟨hi,(h.excess_estimate hτ).trans (by linarith only [hi,ht])⟩

/-- Select one strictly positive flight length. -/
theorem short_step (hs : Short e G) {A : ℝ} (hU : 0 < U) (hA : 0 < A) (hη : 0 < η) :
    ∃ s ∈ Ioc (0:ℝ) 1, ∀ n,
      (∫ p, change (e n) s (G n) p ^ 2 ∂phaseBox U A) ≤ η := by
  have hh := (hs U A η hU hA hη).filter_mono
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact ((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and hh).exists

/-- The dispersion cost tends to zero for a fixed flight and fixed
threshold, however small. -/
theorem dispersion_small (he : Tendsto e atTop (𝓝 0)) (B τ U C s : ℝ) :
    Tendsto (fun n => (e n ^ 2 / τ * B) * (U*C * ((s^3)⁻¹*C))) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul] using
    ((((he.pow 2).div_const τ).mul_const B).mul_const (U*C * ((s^3)⁻¹*C)))

/-- The continuation of the endpoints leaves all the short-flight
errors unchanged on the original slab. -/
theorem change_extend (he : ε ∈ Icc 0 1) (hs : s ∈ Ioc 0 1) (F : Gas) (U A : ℝ) :
    (∫ p, change ε s (fluct ε (extend (U+1) F)) p ^ 2 ∂phaseBox U A) =
      ∫ p, change ε s (fluct ε F) p ^ 2 ∂phaseBox U A := by
  have ht : ∀ᵐ p ∂phaseBox U A, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  refine integral_congr_ae ?_
  filter_upwards [ht] with p hp
  have h₁ : p.1.1 ∈ Icc 0 (U+1) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hp
  have h₂ : p.1.1 + ε*s ∈ Icc 0 (U+1) :=
    ⟨add_nonneg hp.1 (mul_nonneg he.1 hs.1.le),
      add_le_add hp.2 ((mul_le_of_le_one_left hs.1.le he.2).trans hs.2)⟩
  simp only [change,fluct,extend_eq F h₁,extend_eq F h₂]

/-- The same agreement for the projected error, with no velocity cutoff. -/
theorem residual_extend (ε : ℝ) (F : Gas) (U R : ℝ) :
    (∫ p, field (residual (fluct ε (extend (U+1) F))) p ^ 2 ∂cylinder U R) =
      ∫ p, field (residual (fluct ε F)) p ^ 2 ∂cylinder U R := by
  have ht : ∀ᵐ p ∂cylinder U R, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  refine integral_congr_ae ?_
  filter_upwards [ht] with p hp
  have h₁ : p.1.1 ∈ Icc 0 (U+1) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hp
  have heq : fluct ε (extend (U+1) F) p.1.1 p.1.2 = fluct ε F p.1.1 p.1.2 := by
    funext v
    rw [fluct,fluct,extend_eq F h₁]
  simp only [field,residual,heq]

end BoltzmannBlowup.Fluid.LerayMicro
