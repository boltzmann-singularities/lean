module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornLaw

/-!
# Weak convergence of the projected momentum

The last sentence of Remark 4 in `sec:conclude` concerns the velocity
of the limiting fluctuation. Theorems `momentum_memLp` and
`Convergence.velocity_weak` pass weak L² convergence from phase
space to the three momentum components on a finite time slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X × Vel → ℝ} {ψ : X → ℝ}

omit [SFinite μ] in
/-- A tensor test on the product of the base space and the velocity space. -/
theorem phase_tensor {g : Vel → ℝ} (hψ : MemLp ψ 2 μ) (hg : MemLp g 2 volume) :
    MemLp (fun p : X × Vel => ψ p.1 * g p.2) 2 (μ.prod volume) := by
  refine (memLp_two_iff_integrable_sq
    (hψ.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr ?_
  simp only [Pi.mul_apply, mul_pow]
  exact hψ.integrable_sq.mul_prod hg.integrable_sq

/-- Almost every velocity slice is square integrable. -/
theorem phase_slice (hf : MemLp f 2 (μ.prod volume)) :
    ∀ᵐ x ∂μ, MemLp (fun v => f (x,v)) 2 volume := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

/-- Taking any velocity component of a fluctuation maps the phase L²
space into the L² space on the base. -/
theorem momentum_memLp (hf : MemLp f 2 (μ.prod volume)) (j : Fin 3) :
    MemLp (fun x => momentum (fun v => f (x,v)) j) 2 μ := by
  have hm : AEStronglyMeasurable
      (fun p => 2 * sqrtM p.2 * f p * p.2 j) (μ.prod volume) :=
    (((continuous_sqrtM.const_mul 2).aestronglyMeasurable.comp_snd.mul
      hf.aestronglyMeasurable).mul ((Expansion.temperate_coord j).1.continuous
        |>.aestronglyMeasurable.comp_snd))
  have hm' := hm.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm').mpr ?_
  refine (hf.integrable_sq.integral_prod_left.const_mul 4).mono' (hm'.pow 2) ?_
  filter_upwards [phase_slice hf] with x hx
  rw [Real.norm_eq_abs, abs_sq]
  have h := momentum_lower hx
  have h₁ := Finset.single_le_sum
    (f := fun i => momentum (fun v => f (x,v)) i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h₁.trans (by linarith only [h])

/-- Pairing a momentum component with a base-space test equals the
phase integral against the associated tensor test. -/
theorem momentum_pairing (hf : MemLp f 2 (μ.prod volume))
    (hψ : MemLp ψ 2 μ) (j : Fin 3) :
    (∫ p, f p * (ψ p.1 * (2 * sqrtM p.2 * p.2 j)) ∂μ.prod volume) =
      ∫ x, momentum (fun v => f (x,v)) j * ψ x ∂μ := by
  have hi : Integrable (fun p => f p * (ψ p.1 * (2 * sqrtM p.2 * p.2 j))) (μ.prod volume) :=
    hf.integrable_mul (phase_tensor hψ (momentum_mem j))
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ v, f (x,v) * (ψ x * (2 * sqrtM v * v j))) =
    momentum (fun v => f (x,v)) j * ψ x
  rw [momentum, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun v => by ring)

end

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {U : ℝ}

/-- Weak convergence on each slab passes to the momentum of the
square-root fluctuations. -/
theorem Convergence.velocity_weak (hc : Convergence e F h q) (hU : 0 ≤ U) (j : Fin 3) :
    Weak (slab U) (fun n => fieldComponent (velocity (fluct (e n) (F n))) j)
      (fieldComponent (velocity h) j) := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) (volume : Measure Vel)
  have hw := hc.phase U hU
  refine ⟨fun n => momentum_memLp ((hw.seq n).comp_measurePreserving hp) j,
    momentum_memLp (hw.limit.comp_measurePreserving hp) j, fun ψ hψ => ?_⟩
  let χ := fun p : ST × Vel => ψ p.1 * (2 * sqrtM p.2 * p.2 j)
  let w := χ ∘ MeasurableEquiv.prodAssoc.symm
  have hm : MemLp w 2 (window volume U) :=
    (phase_tensor hψ (momentum_mem j)).comp_measurePreserving hp.symm
  have he (g : Gas) (hg : MemLp (flatten g) 2 (window volume U)) :
      (∫ z, flatten g z * w z ∂window volume U) =
        ∫ z, fieldComponent (velocity g) j z * ψ z ∂slab U := by
    rw [← hp.integral_comp']
    exact momentum_pairing (hg.comp_measurePreserving hp) hψ j
  have hl := hw.test w hm
  simp_rw [he h hw.limit, he _ (hw.seq _)] at hl
  exact hl

end BoltzmannBlowup.Fluid.LerayEntropy
