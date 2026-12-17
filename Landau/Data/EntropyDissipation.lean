module

public import Landau.Data.EntropyRate

/-!
# Integrability of the three-fold entropy production

Section 4.1, the entropy identity for (1.1) (`eq:Landau`). This file
relates the local dissipation to the three-fold integral. In particular
the integrability statement concerns the full spatial and velocity product
measure. We state the global result in `EntropyIdentity`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau

/-- Total local dissipation integrated over position, as a function of time. -/
def dissipationAt (f : Gas) (t : ℝ) : ℝ :=
  dissipation (fun z : Phase => f t z.1 z.2)

/-- Total entropy of a physical slice before focusing. -/
def entropyAt (f : Gas) (t : ℝ) : ℝ :=
  entropy (fun z : Phase => f t z.1 z.2)

/-- The absolute velocity flux of entropy on a phase slice. -/
def entropyFlux (f : Gas) (t : ℝ) (z : Phase) : ℝ :=
  ‖z.2‖ * (f t z.1 z.2 * |Real.log (f t z.1 z.2)|)

/-- The full entropy balance in §4.1. The two velocity integrals are
absolutely convergent jointly with the integral in position. -/
structure EntropyIdentity (ε A : ℝ) (f : Gas) (F : Phase → ℝ) : Prop where
  /-- Uniform integrability bound for the transport flux. -/
  flux : ∃ B : ℝ, ∀ t ∈ Ico (0:ℝ) 1,
    Integrable (entropyFlux f t) (volume.prod volume) ∧
      (∫ z, entropyFlux f t z ∂volume.prod volume) ≤ B
  /-- The trace has finite absolute entropy. -/
  finite : Integrable (fun z => F z * Real.log (F z)) (volume.prod volume)
  /-- Convergence of the entropy at the endpoint. -/
  limit : Tendsto (entropyAt f) (𝓝[<] 1) (𝓝 (entropy F))
  /-- Absolute convergence on position and both velocities. -/
  pairs : ∀ t ∈ Ico (0:ℝ) 1, Integrable
    (fun z : Vel × Vel × Vel => entropyPair (f t z.1) z.2) (volume.prod (volume.prod volume))
  /-- The dissipation is nonnegative and obeys the sharp rate. -/
  bound : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ dissipationAt f t ∧
    dissipationAt f t ≤ A * ε ^ 2 * Lambda (1-t) ^ (1 / 4 : ℝ)
  /-- Differential form, including the right derivative at zero. -/
  derivative : ∀ t ∈ Ico (0:ℝ) 1,
    HasDerivWithinAt (entropyAt f) (-dissipationAt f t) (Ico 0 1) t
  /-- Finite time integral of the dissipation. -/
  integrable : IntervalIntegrable (dissipationAt f) volume 0 1
  /-- Quantitative total dissipation bound. -/
  total : (∫ t in (0:ℝ)..1, dissipationAt f t) ≤ 4 * (A * ε ^ 2)
  /-- Integrated identity before the focusing time. -/
  balance : ∀ t ∈ Ico (0:ℝ) 1,
    entropyAt f t + (∫ r in (0:ℝ)..t, dissipationAt f r) = entropyAt f 0
  /-- Integrated identity through the endpoint. -/
  endpoint : entropy F + (∫ t in (0:ℝ)..1, dissipationAt f t) = entropyAt f 0

/-- No negative production is possible for a positive phase density. -/
theorem dissipation_nonneg {F : Phase → ℝ} (hf : ∀ z, 0 ≤ F z) : 0 ≤ dissipation F :=
  integral_nonneg fun x => div_nonneg
    (integral_nonneg fun z => entropyPair_nonneg (fun v => hf (x,v)) z) zero_le_two

/-- For nonnegative fields, finite local pair integrals and an integrable
local dissipation imply joint integrability on (x,v,w). -/
theorem integrable_triple_of_local {h : Vel → Vel → ℝ}
    (hn : ∀ x v, 0 ≤ h x v)
    (hm : Measurable (fun z : Vel × Vel × Vel => entropyPair (h z.1) z.2))
    (hp : ∀ x, Integrable (entropyPair (h x)) (volume.prod volume))
    (hd : Integrable (fun x => localDissipation (h x))) :
    Integrable (fun z : Vel × Vel × Vel => entropyPair (h z.1) z.2)
      (volume.prod (volume.prod volume)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall hp, (hd.mul_const 2).congr (.of_forall fun x => ?_)⟩
  simp only [localDissipation, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_of_nonneg (entropyPair_nonneg (hn x) _)]

/-- The dissipation as the product-space pair integral with symmetry factor one half. -/
theorem EntropyIdentity.dissipation_eq {ε A : ℝ} {f : Gas} {F : Phase → ℝ}
    (h : EntropyIdentity ε A f F) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    dissipationAt f t =
      (∫ z : Vel × Vel × Vel, entropyPair (f t z.1) z.2 ∂volume.prod (volume.prod volume)) / 2 := by
  rw [integral_prod _ (h.pairs t ht), ← integral_div]
  rfl

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Uniform bound on the entropy flux in physical coordinates. -/
theorem entropy_flux :
    ∃ B : ℝ, ∀ t ∈ Ico (0:ℝ) 1,
      Integrable (entropyFlux (physical ε g) t) (volume.prod volume) ∧
      (∫ z, entropyFlux (physical ε g) t z ∂volume.prod volume) ≤ B := by
  let M := ε * C 0
  refine ⟨∫ z, entropyMajorant M z ∂volume.prod volume, fun t ht => ?_⟩
  have hm : Measurable (entropyFlux (physical ε g) t) := by
    have hx := (hg.smooth_physical ht).continuous.measurable
    exact measurable_snd.norm.mul (hx.mul (continuous_abs.measurable.comp
      (Real.measurable_log.comp hx)))
  refine integral_le_of_sheared_majorant (s := 1-t) hm (integrable_entropyMajorant M)
    (fun z => ?_)
  have he := hg.positive ht z.1 z.2
  have hn := mul_nonneg he.le (abs_nonneg (Real.log (physical ε g t z.1 z.2)))
  exact ⟨mul_nonneg (norm_nonneg _) hn, (mul_le_mul_of_nonneg_right
    (norm_le_bracket z.2) hn).trans (entropy_flux_le he.le (mul_pos hg.pos (hg.const_pos 0)).le
      ((le_abs_self _).trans (hg.physical_bound ht z)))⟩

/-- Joint continuity of each component of the logarithmic velocity gradient. -/
theorem continuous_logVelocity (ht : t ∈ Ico (0:ℝ) 1) (i : Fin 3) :
    Continuous (fun z : Phase => logVelocity (physical ε g t z.1) z.2 i) := by
  have hc := (hg.smooth t ht).continuous_fderiv (by simp)
  simp only [logVelocity_apply, physical_first (hg.smooth _ ht)]
  exact (continuous_const.mul ((hc.comp (shearCLM (1-t)).continuous).clm_apply
    continuous_const)).div (hg.smooth_physical ht).continuous (fun z => (hg.positive ht _ _).ne')

/-- The entropy production is jointly measurable in position and both velocities. -/
theorem measurable_entropyPair (ht : t ∈ Ico (0:ℝ) 1) :
    Measurable (fun z : Vel × Vel × Vel => entropyPair (physical ε g t z.1) z.2) := by
  let a := fun z : Vel × Vel × Vel => (z.1,z.2.1)
  let b := fun z : Vel × Vel × Vel => (z.1,z.2.2)
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have hc := (hg.smooth_physical ht).continuous.measurable
  have hd (i : Fin 3) := ((hg.continuous_logVelocity ht i).measurable.comp ha).sub
    ((hg.continuous_logVelocity ht i).measurable.comp hb)
  have hu : Measurable (fun z : Vel × Vel × Vel => z.2.1 - z.2.2) := by fun_prop
  simp only [entropyPair, form, PiLp.sub_apply]
  refine ((hc.comp ha).mul (hc.comp hb)).mul ?_
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (((measurable_K i j).comp hu).mul (hd i)).mul (hd j)

end Controlled
end Landau
