module

public import BoltzmannBlowup.Fluid.Moments.Logarithm

/-!
# Continuity of relative entropy

The weighted segment estimate and the strong trace imply entropy
continuity, including at the exceptional time in `th:main` (i).
The same estimate will control the change of initial entropy on
adding the pulse in `eq:datum`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {f g : Vel → Vel → ℝ} {K D : ℝ}

/-- Entropy density as a function on phase space. -/
def density (f : Vel → Vel → ℝ) (z : Phase) := entropyTerm z.2 (f z.1 z.2)

/-- The relative entropy density is measurable for every measurable gas. -/
theorem density_meas (h : Measurable (Function.uncurry f)) : Measurable (density f) := by
  have hm : Measurable (fun z : Phase => M z.2) := continuous_M.measurable.comp measurable_snd
  exact ((h.mul (h.div hm).log).sub h).add hm

/-- Finiteness of relative entropy from the fluctuation and the logarithm bound. -/
theorem entropy_int (h : Bound 2 (f - equilibrium) D) (hp : ∀ x v, 0 < f x v)
    (hl : ∀ x v, |logRatio v (f x v)| ≤ K * bracket v ^ (2 : ℝ)) :
    Integrable (density f) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry f) := by
    have h' : Measurable (Function.uncurry (f - equilibrium + equilibrium)) :=
      h.measurable.add equilibrium_meas
    rwa [sub_add_cancel] at h'
  exact (h.integrable.const_mul K).mono' (density_meas hm).aestronglyMeasurable
    (ae_of_all _ fun z => entropyTerm_bound (hp z.1 z.2) (hl z.1 z.2))

/-- Global Lipschitz estimate in the second-moment topology. -/
theorem entropy_difference (h : Bound 2 (f - g) D) (hK : 0 ≤ K)
    (hfi : Integrable (density f) (volume.prod volume))
    (hgi : Integrable (density g) (volume.prod volume))
    (hfp : ∀ x v, 0 < f x v) (hgp : ∀ x v, 0 < g x v)
    (hfl : ∀ x v, |logRatio v (f x v)| ≤ K * bracket v ^ (2 : ℝ))
    (hgl : ∀ x v, |logRatio v (g x v)| ≤ K * bracket v ^ (2 : ℝ)) :
    |entropy f - entropy g| ≤ K * D := by
  change |(∫ z, density f z ∂volume.prod volume) - ∫ z, density g z ∂volume.prod volume| ≤ _
  rw [← integral_sub hfi hgi]
  have hn : ∀ᵐ z ∂volume.prod volume,
      ‖density f z - density g z‖ ≤ K * phaseWeight 2 (f - g) z :=
    ae_of_all _ fun z => entropyTerm_lipschitz (hfp z.1 z.2) (hgp z.1 z.2)
      (hfl z.1 z.2) (hgl z.1 z.2)
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul K) hn).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le hK

namespace Control

variable {ε T U B c : ℝ} {F : Gas}

/-- The uniform quadratic logarithm estimate on the closed slab. -/
theorem log_le (h : Control ε T U B c D F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    |logRatio v (F t x v)| ≤ logConstant c (2 * B) * bracket v ^ (2 : ℝ) :=
  log_bound_thermal h.floor_pos (h.lower _ ht _ _) (h.upper ht x v)

/-- The entropy is finite throughout the closed slab. -/
theorem entropy_finite (h : Control ε T U B c D F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    Integrable (density (F t)) (volume.prod volume) :=
  entropy_int (h.phase t ht) (h.positive ht) (h.log_le ht)

/-- The entropy is continuous even across the focusing time. -/
theorem entropy_continuous (h : Control ε T U B c D F) :
    ContinuousOn (fun t => entropy (F t)) (Icc 0 U) := by
  intro t ht
  have hh := (h.strong ht).const_mul (logConstant c (2*B))
  rw [mul_zero] at hh
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.dist_eq]
  exact entropy_difference (h.difference hs ht).exact_norm (logConstant_pos _ _).le
    (h.entropy_finite hs) (h.entropy_finite ht) (h.positive hs) (h.positive ht)
    (h.log_le hs) (h.log_le ht)

end Control

end BoltzmannBlowup.Fluid.Moments
