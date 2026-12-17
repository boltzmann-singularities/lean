module

public import Landau.Data.Entropy
public import Landau.Data.Trace

/-!
# Convergence of entropy at the focusing time

Section 4.1 after the entropy identity. The signed densities converge
in L¹, even with a factor ⟨v⟩. In particular the entropy converges.
This argument uses only the pointwise comparison, strict positivity,
and the established convergence of the physical density.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace Landau

/-- The entropy functional in phase space. -/
def entropy (F : Phase → ℝ) : ℝ :=
  ∫ z, F z * Real.log (F z) ∂volume.prod volume

/-- Continuity of the sheared entropy majorant. -/
theorem continuous_entropyMajorant (M : ℝ) : Continuous (entropyMajorant M) := by
  have h₁ : Continuous (fun z : Phase => bracket z.1) := continuous_bracket.comp continuous_fst
  have h₂ : Continuous (fun z : Phase => bracket z.2) := continuous_bracket.comp continuous_snd
  exact (continuous_const.mul (((h₂.pow 2).mul (h₁.pow 2)).mul continuous_P)).add
    ((Real.continuous_exp.comp h₁.neg).mul (h₂.mul (Real.continuous_exp.comp h₂.neg)))

/-- Any weight between zero and the velocity bracket is admissible in
the pointwise estimate on the absolute entropy. -/
theorem entropy_test_le {r M a : ℝ} {y v : Vel} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : r ≤ M * P y v) (ha : |a| ≤ bracket v) :
    |a * (r * Real.log r)| ≤ entropyMajorant M (y,v) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_right ha (mul_nonneg hr (abs_nonneg _))).trans
    (entropy_flux_le hr hM h)

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Before focusing, the entropy density with any test dominated by ⟨v⟩
is absolutely integrable. -/
theorem integrable_tested_entropy {ψ : Phase → ℝ} (hm : Measurable ψ)
    (hψ : ∀ z, |ψ z| ≤ bracket z.2) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (fun z : Phase =>
      ψ z * (physical ε g t z.1 z.2 * Real.log (physical ε g t z.1 z.2))) (volume.prod volume) := by
  have hi := (measurePreserving_flight_shear (1 - t)).integrable_comp_of_integrable
    (integrable_entropyMajorant (ε * C 0))
  have hf := (hg.smooth_physical ht).continuous.measurable
  refine hi.mono' (hm.mul (hf.mul (Real.measurable_log.comp hf))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs]
  exact entropy_test_le (hg.positive ht _ _).le (mul_pos hg.pos (hg.const_pos 0)).le
    ((le_abs_self _).trans (hg.physical_bound ht z)) (hψ z)

/-- The initial and pre-focusing absolute entropy estimates also imply
integrability of the signed density. -/
theorem integrable_entropy {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (fun z : Phase =>
      physical ε g t z.1 z.2 * Real.log (physical ε g t z.1 z.2)) (volume.prod volume) := by
  simpa only [one_mul] using hg.integrable_tested_entropy (ψ := fun _ => 1) measurable_const
    (fun z => by rw [abs_one]; exact one_le_bracket z.2) ht

/-- Strong convergence of the entropy density with a test dominated by ⟨v⟩. -/
theorem tested_entropy_trace {ψ : Phase → ℝ} (hm : Measurable ψ)
    (hψ : ∀ z, |ψ z| ≤ bracket z.2) :
    let F := fun t (z : Phase) =>
      ψ z * (physical ε g t z.1 z.2 * Real.log (physical ε g t z.1 z.2))
    let G := fun z => ψ z * (focusTrace ε g z * Real.log (focusTrace ε g z))
    Integrable G (volume.prod volume) ∧
      Tendsto (fun t => ∫ z, |F t z - G z| ∂volume.prod volume) (𝓝[<] 1) (𝓝 0) := by
  intro F G
  have hc := hg.focusTrace_c1.continuous.measurable
  have hG : Measurable G := hm.mul (hc.mul (Real.measurable_log.comp hc))
  refine integral_abs_sub_tendsto_of_shear (integrable_entropyMajorant (ε * C 0))
    (continuous_entropyMajorant _) ?_ hG ?_
  · intro t ht
    have hf := (hg.smooth_physical ht).continuous.measurable
    refine ⟨hm.mul (hf.mul (Real.measurable_log.comp hf)), fun z => ?_⟩
    exact entropy_test_le (hg.positive ht _ _).le (mul_pos hg.pos (hg.const_pos 0)).le
      ((le_abs_self _).trans (hg.physical_bound ht z)) (hψ z)
  · intro z
    have hu := hg.focusTrace_tendsto.tendsto_at z
    exact (hu.mul ((Real.continuousAt_log (hg.focusTrace_pos z).ne').tendsto.comp hu)).const_mul _

/-- Integrability of the signed trace and convergence of the total entropy. -/
theorem entropy_trace :
    Integrable (fun z => focusTrace ε g z * Real.log (focusTrace ε g z)) (volume.prod volume) ∧
    Tendsto (fun t => entropy (fun z : Phase => physical ε g t z.1 z.2))
      (𝓝[<] 1) (𝓝 (entropy (focusTrace ε g))) := by
  have h := hg.tested_entropy_trace (ψ := fun _ => 1) measurable_const
    (fun z => by rw [abs_one]; exact one_le_bracket z.2)
  simp only [one_mul] at h
  refine ⟨h.1, integral_tendsto_of_abs_sub ?_ h.1 h.2⟩
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  exact hg.integrable_entropy ht

end Controlled
end Landau
