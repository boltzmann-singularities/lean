module

public import Landau.Data.TraceC1

/-!
# Energy-weighted L¹ convergence and the physical trace

Section 4.1 of Theorem 1 (`theo:main`). The physical majorants are
translations of the fixed integrable functions from `Landau.Data.Moments`.
We prove convergence in the absolute integral for any family under these
translations, then combine the kinetic energy case with the Cᵦ¹ bound.
The main theorem is `Controlled.trace`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace Landau

/-- A convergent family bounded by a sheared majorant has a finite L¹
trace and converges to it in L¹. -/
theorem integral_abs_sub_tendsto_of_shear {F : ℝ → Phase → ℝ} {G H : Phase → ℝ}
    (hH : Integrable H (volume.prod volume)) (hc : Continuous H)
    (hF : ∀ t ∈ Ico (0:ℝ) 1, Measurable (F t) ∧
      ∀ z, |F t z| ≤ H (shearCLM (1 - t) z))
    (hG : Measurable G) (h : ∀ z, Tendsto (fun t => F t z) (𝓝[<] 1) (𝓝 (G z))) :
    Integrable G (volume.prod volume) ∧
      Tendsto (fun t => ∫ z, |F t z - G z| ∂volume.prod volume) (𝓝[<] 1) (𝓝 0) := by
  have he : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hg (z : Phase) : |G z| ≤ H z := by
    have hs : Tendsto (fun t => shearCLM (1-t) z) (𝓝[<] (1:ℝ)) (𝓝 z) := by
      have h₀ : Continuous (fun s => shearCLM s z) := continuous_shearCLM.clm_apply continuous_const
      simpa only [Function.comp_def, shearCLM_apply, zero_smul, add_zero, Prod.mk.eta] using
        (h₀.tendsto 0).comp remaining_tendsto_zero
    exact le_of_tendsto_of_tendsto (h z).abs ((hc.tendsto _).comp hs)
      (he.mono fun t ht => (hF t ht).2 z)
  refine ⟨hH.mono' hG.aestronglyMeasurable (Eventually.of_forall fun z =>
    (Real.norm_eq_abs _).trans_le (hg z)), ?_⟩
  refine tendsto_zero_of_sheared_bound remaining_tendsto_zero hH hc
    (fun z => (abs_nonneg _).trans (hg z)) ?_ ?_
  · filter_upwards [he] with t ht
    have hf := hF t ht
    refine ⟨(continuous_abs.measurable.comp (hf.1.sub hG)).aestronglyMeasurable, ?_⟩
    intro z
    simp only [zero_smul, add_zero, Prod.mk.eta]
    exact ⟨abs_nonneg _, (abs_sub _ _).trans (add_le_add (hf.2 z) (hg z))⟩
  · intro z
    simpa using ((h z).sub_const (G z)).abs

/-- Absolute integral convergence implies convergence of the signed integrals. -/
theorem integral_tendsto_of_abs_sub {ι : Type*} {l : Filter ι}
    {F : ι → Phase → ℝ} {G : Phase → ℝ}
    (hF : ∀ᶠ t in l, Integrable (F t) (volume.prod volume))
    (hG : Integrable G (volume.prod volume))
    (h : Tendsto (fun t => ∫ z, |F t z - G z| ∂volume.prod volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ z, F t z ∂volume.prod volume) l (𝓝 (∫ z, G z ∂volume.prod volume)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hF, h.eventually (gt_mem_nhds hδ)] with t ht h'
  rw [Real.dist_eq, ← integral_sub ht hG]
  exact (abs_integral_le_integral_abs).trans_lt h'

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The trace has finite kinetic energy, and the physical density
converges to it in L¹ with the full energy weight. -/
theorem focusTrace_energy :
    Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * focusTrace ε g z) (volume.prod volume) ∧
    Tendsto (fun t => ∫ z : Phase, (1 + ‖z.2‖ ^ 2) *
      |physical ε g t z.1 z.2 - focusTrace ε g z| ∂volume.prod volume) (𝓝[<] 1) (𝓝 0) := by
  let F := fun t (z : Phase) => (1 + ‖z.2‖ ^ 2) * physical ε g t z.1 z.2
  let G := fun z : Phase => (1 + ‖z.2‖ ^ 2) * focusTrace ε g z
  let H := fun z : Phase => ε * C 0 * (bracket z.2 ^ 2 * P z.1 z.2)
  have hi : Integrable H (volume.prod volume) := by
    simpa only [pow_zero, mul_one] using (integrable_moving_weight 0).const_mul (ε * C 0)
  have hc : Continuous H := continuous_const.mul
    (((continuous_bracket.comp continuous_snd).pow 2).mul continuous_P)
  have hW : Continuous (fun z : Phase => 1 + ‖z.2‖ ^ 2) := by fun_prop
  have hF (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      Measurable (F t) ∧ ∀ z, |F t z| ≤ H (shearCLM (1-t) z) := by
    refine ⟨(hW.mul (hg.smooth_physical ht).continuous).measurable, fun z => ?_⟩
    simp only [F, H, shearCLM_apply, bracket_sq, abs_mul, abs_of_nonneg
      (show 0 ≤ 1 + ‖z.2‖ ^ 2 by positivity)]
    rw [mul_left_comm (ε * C 0)]
    exact mul_le_mul_of_nonneg_left (hg.physical_bound ht z) (by positivity)
  have hG : Measurable G := (hW.mul hg.focusTrace_c1.continuous).measurable
  have ht (z : Phase) : Tendsto (fun t => F t z) (𝓝[<] 1) (𝓝 (G z)) :=
    (hg.focusTrace_tendsto.tendsto_at z).const_mul _
  have h := integral_abs_sub_tendsto_of_shear hi hc hF hG ht
  refine ⟨h.1, ?_⟩
  have hw (z : Phase) : |1 + ‖z.2‖ ^ 2| = 1 + ‖z.2‖ ^ 2 := abs_of_nonneg (by positivity)
  simpa only [F, G, ← mul_sub, abs_mul, hw] using h.2

/-- Theorem 1. A positive physical trace exists at time one, with uniform
convergence through order one and energy-weighted L¹ convergence. -/
theorem trace : Trace (physical ε g) (focusTrace ε g) :=
  ⟨hg.focusTrace_c1, hg.focusTrace_uniform, hg.focusTrace_energy⟩

end Controlled
end Landau
