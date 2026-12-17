module

public import Landau.Sharp.Bounds

/-!
# Supremum asymptotics of the physical derivatives

The common two-sided bound in `Controlled.sharp` implies the two
asymptotic order comparisons in the paragraph following Theorem 1.
In fact the quotient of the two supremum norms tends to one, since
their difference is bounded by the uniform streaming estimate.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Asymptotics

namespace Landau.SharpDerivativeBounds

variable {ε A : ℝ} {f : Gas} (h : SharpDerivativeBounds ε A f)

private theorem theta_of_rate {F G : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hG : Tendsto G (𝓝[<] 1) atTop)
    (h : ∀ᶠ t in 𝓝[<] (1 : ℝ), a * G t ≤ F t ∧ F t ≤ b * G t) :
    F =Θ[𝓝[<] 1] G := by
  constructor
  · refine isBigO_iff.mpr ⟨b, ?_⟩
    filter_upwards [hG.eventually_ge_atTop 0, h] with t hp ht
    have hf := (mul_nonneg ha.le hp).trans ht.1
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg hp]
    exact ht.2
  · refine isBigO_iff.mpr ⟨a⁻¹, ?_⟩
    filter_upwards [hG.eventually_ge_atTop 0, h] with t hp ht
    have hf := (mul_nonneg ha.le hp).trans ht.1
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg hp, le_inv_mul_iff₀ ha]
    exact ht.1

include h

/-- Both derivative norms diverge to positive infinity. -/
theorem atTop :
    Tendsto (fun t => phaseSup (partialTime f t)) (𝓝[<] 1) atTop ∧
    Tendsto (fun t => phaseSup (transportDerivative f t)) (𝓝[<] 1) atTop := by
  obtain ⟨a, _, ha, _, hb⟩ := h.rates
  have hl := (tendsto_sharpScale h.pos).const_mul_atTop ha
  exact ⟨tendsto_atTop_mono' _ (hb.mono fun _ ht => ht.1) hl,
    tendsto_atTop_mono' _ (hb.mono fun _ ht => ht.2.2.1) hl⟩

/-- The material derivative has order ε²(log M)^(1/4). -/
theorem material_theta :
    (fun t => phaseSup (transportDerivative f t)) =Θ[𝓝[<] 1] sharpScale ε := by
  obtain ⟨a, b, ha, _, hb⟩ := h.rates
  exact theta_of_rate (b := b) ha (tendsto_sharpScale h.pos) (hb.mono fun _ ht => ht.2.2)

/-- The ordinary time derivative has the same order. -/
theorem time_theta :
    (fun t => phaseSup (partialTime f t)) =Θ[𝓝[<] 1] sharpScale ε := by
  obtain ⟨a, b, ha, _, hb⟩ := h.rates
  exact theta_of_rate (b := b) ha (tendsto_sharpScale h.pos)
    (hb.mono fun _ ht => ⟨ht.1, ht.2.1⟩)

/-- The two comparisons in the manuscript, in the notation for asymptotic order. -/
theorem compare :
    ((fun t => phaseSup (partialTime f t)) =Θ[𝓝[<] 1]
      (fun t => phaseSup (transportDerivative f t))) ∧
    ((fun t => phaseSup (transportDerivative f t)) =Θ[𝓝[<] 1] sharpScale ε) :=
  ⟨h.time_theta.trans h.material_theta.symm, h.material_theta⟩

/-- The contribution of free streaming to the supremum norms is uniformly bounded. -/
theorem difference {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    |phaseSup (partialTime f t) - phaseSup (transportDerivative f t)| ≤ A * ε := by
  obtain ⟨h₁, h₂, h₃⟩ := h.bounded _ ht
  refine abs_phaseSup_sub_le h₁ h₂ fun x v => ?_
  rw [transportDerivative_eq, sub_add_cancel_left, abs_neg]
  exact (h₃.le _ _).trans (h.transport _ ht)

/-- Stronger comparison by an exact limit of the quotient of norms. -/
theorem ratio :
    Tendsto (fun t => phaseSup (partialTime f t) / phaseSup (transportDerivative f t))
      (𝓝[<] 1) (𝓝 1) := by
  have hm := h.atTop.2
  have hd := Singularity.tendsto_div_of_abs_le
    (Singularity.eventually_preFocus.mono fun _ ht => h.difference ht) hm
  have hp := hd.add_const 1
  rw [zero_add] at hp
  refine hp.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with t ht
  rw [sub_div, div_self ht.ne', sub_add_cancel]

end Landau.SharpDerivativeBounds
