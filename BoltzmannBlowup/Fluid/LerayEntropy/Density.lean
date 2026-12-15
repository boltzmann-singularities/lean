module

public import BoltzmannBlowup.Fluid.LerayEntropy.Root
public import BoltzmannBlowup.Fluid.Moments.Fubini

/-!
# The uniform fluctuation estimate

GSR Proposition 2.3 for Remark 4, `sec:conclude`. The square-root
fluctuation satisfies the same bound at every time, independent of
both the time and the Knudsen number. Multiplying by the length of
the interval gives the spacetime estimate `Family.fluct_window`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {ε U t C : ℝ} {e : ℕ → ℝ} {G : Gas} {F : ℕ → Gas}

/-- Measurability of the fluctuation on a finite time window. -/
theorem fluct_meas (h : Renormalized ε 0 U G) :
    AEStronglyMeasurable (flatten (fluct ε G)) (window volume U) := by
  obtain ⟨H,hm,he⟩ := h.joint
  have hh : Measurable (flatten (fluct ε H)) :=
    (hm.sqrt.sub (continuous_sqrtM.measurable.comp measurable_snd.snd)).div_const _
  refine hh.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz
  simp only [flatten,fluct,he _ hz]

/-- The sharp pointwise bound at fixed time. -/
theorem fluct_slice (h : Renormalized ε 0 U G) (ht : t ∈ Icc 0 U) :
    SquareBound (volume.prod volume) (Function.uncurry (fluct ε G t))
      (entropy (G t) / ε^2) := by
  have hm : Measurable (Function.uncurry (fluct ε G t)) :=
    ((h.slice_measurable ht).sqrt.sub (continuous_sqrtM.measurable.comp measurable_snd))
      |>.div_const _
  refine SquareBound.of_le hm ((h.entropy_law.finite _ ht).div_const (ε^2)) ?_ ?_
  · filter_upwards [h.nonnegative _ ht] with z hz
    rw [Function.uncurry_apply_pair,fluct,div_pow]
    exact div_le_div_of_nonneg_right (sqrt_entropy _ hz) (sq_nonneg ε)
  · rw [integral_div]
    exact le_rfl

/-- The family always has strictly positive Knudsen numbers. -/
theorem Family.positive (h : Family e F C) (n : ℕ) : 0 < e n :=
  (h.solution n 0 le_rfl).knudsen

/-- Uniform bound on the scaled entropy of every time slice. -/
theorem Family.entropy_le (h : Family e F C) (n : ℕ) (ht : 0 ≤ t) :
    Fluid.entropy (F n t) / e n ^ 2 ≤ C :=
  (div_le_iff₀ (pow_pos (h.positive n) 2)).mpr
    (((h.solution n t ht).entropy_le ⟨ht,le_rfl⟩).trans (h.entropy n))

/-- GSR (2.20), in the unweighted variables. -/
theorem Family.fluct_slice (h : Family e F C) (n : ℕ) (ht : 0 ≤ t) :
    SquareBound (volume.prod volume) (Function.uncurry (fluct (e n) (F n) t)) C :=
  (LerayEntropy.fluct_slice (h.solution n t ht) ⟨ht,le_rfl⟩).widen (h.entropy_le n ht)

/-- The constant in the entropy bound is necessarily nonnegative. -/
theorem Family.nonneg (h : Family e F C) : 0 ≤ C :=
  (h.fluct_slice 0 le_rfl).nonneg

/-- Square integrability in spacetime with a bound linear in time. -/
theorem Family.fluct_window (h : Family e F C) (n : ℕ) (hU : 0 ≤ U) :
    MemLp (flatten (fluct (e n) (F n))) 2 (window volume U) ∧
    (∫ z, flatten (fluct (e n) (F n)) z ^ 2 ∂window volume U) ≤ U*C := by
  have hm := fluct_meas (h.solution n U hU)
  have hi : IntegrableOn (fun _ => C) (Icc 0 U) := continuousOn_const.integrableOn_Icc
  have he := Moments.integrate_bounds
    (u := fun z => flatten (fluct (e n) (F n)) z ^ 2)
    (hm.aemeasurable.pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _) hi
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      ⟨(h.fluct_slice n ht.1).int,(h.fluct_slice n ht.1).le⟩)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr he.1,he.2.trans ?_⟩
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hU]

end BoltzmannBlowup.Fluid.LerayEntropy
