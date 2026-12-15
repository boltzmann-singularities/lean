module

public import BoltzmannBlowup.Fluid.Renormalized.Normalizers
public import BoltzmannBlowup.Fluid.Renormalized.Tests

/-!
# Integrability of transported tests

For Remark 4, `sec:conclude`, spatial localisation leaves a finite
Maxwellian contribution. Together with the integrability of the
fluctuation this proves `MildData.probe_int`, including tests of
mass conservation without any velocity truncation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

open Moments

variable {ε T U B t : ℝ} {F : Gas} {Γ γ : ℝ → ℝ} {p q : ℝ → Phase → ℝ}
  {K : Set Vel}

/-- A second moment with the equilibrium contribution localised to K. -/
def majorant (K : Set Vel) (f : Vel → Vel → ℝ) (z : Phase) :=
  phaseWeight 2 (f - equilibrium) z +
    2 * (K.indicator (fun _ => (1:ℝ)) z.1 * vWeight 2 M z.2)

/-- This majorant is nonnegative even away from K. -/
theorem majorant_nonneg (K : Set Vel) (f : Vel → Vel → ℝ) (z : Phase) :
    0 ≤ majorant K f z :=
  add_nonneg (phaseWeight_nonneg _ _ _) (mul_nonneg zero_le_two
    (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (vWeight_nonneg _ _ _)))

/-- On K the majorant controls the first moment of the density
and of the Maxwellian. -/
theorem majorant_dom {f : Vel → Vel → ℝ} {z : Phase} (hz : z.1 ∈ K)
    (hf : 0 ≤ f z.1 z.2) :
    (f z.1 z.2 + M z.2) * bracket z.2 ≤ majorant K f z := by
  have hv := M_pos z.2
  have hb := bracket_one z.2
  have hw : bracket z.2 ≤ bracket z.2 ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  refine (mul_le_mul_of_nonneg_left hw (add_nonneg hf hv.le)).trans ?_
  unfold majorant phaseWeight vWeight
  simp only [indicator_of_mem hz,one_mul,Pi.sub_apply,equilibrium,abs_of_pos hv]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (f z.1 z.2 - M z.2))
    (weight_pos 2 z.2).le]

/-- The localised equilibrium part has a finite integral on all phase space. -/
theorem localized_equilibrium (hK : IsCompact K) :
    Integrable (fun z : Phase => 2 * (K.indicator (fun _ => (1:ℝ)) z.1 * vWeight 2 M z.2))
      (volume.prod volume) := by
  have hi : Integrable (K.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)
  exact (hi.mul_prod equilibrium_moment.integrable).const_mul 2

namespace MildData

/-- Integrability over the whole time slab. -/
theorem majorant_int (h : MildData ε T U B F) (hK : IsCompact K) :
    Integrable (fun z : ℝ × Phase => majorant K (F z.1) z.2) (slab 0 U) :=
  h.fluctuation_int.add ((localized_equilibrium hK).comp_snd (volume.restrict (Icc 0 U)))

/-- Integrability at every time, including the endpoints. -/
theorem majorant_slice (h : MildData ε T U B F) (hK : IsCompact K)
    (ht : t ∈ Icc 0 U) : Integrable (majorant K (F t)) (volume.prod volume) := by
  obtain ⟨_,_,hb⟩ := h.trace.bounded
  exact (hb t ht).integrable.add (localized_equilibrium hK)

/-- A common bound for the density times the test and times its transport derivative. -/
theorem probe_dom (h : MildData ε T U B F) (hn : Bounded Γ γ) (hp : Probe ε p q) :
    ∃ A : ℝ, ∃ K : Set Vel, IsCompact K ∧ ∀ t ∈ Icc 0 U, ∀ z,
      ‖normalized Γ F t z * p t z‖ ≤ A * majorant K (F t) z ∧
      ‖normalized Γ F t z * q t z‖ ≤ A * majorant K (F t) z := by
  obtain ⟨C,hC,K,hK,hb⟩ := hp.bound
  obtain ⟨D,hD,hd⟩ := hn.growth
  refine ⟨D*C,K,hK,fun t ht z => ?_⟩
  obtain ⟨hi,hj,hz⟩ := hb t z
  by_cases hk : z.1 ∈ K
  · have hf := (h.positive t ht z.1 z.2).le
    have hv := (M_pos z.2).le
    have h₁ := hd z.2 _ hf
    have h₂ := (mul_le_mul h₁ (le_refl (C * bracket z.2))
      (mul_nonneg hC (bracket_pos _).le) (mul_nonneg hD (add_nonneg hf hv)))
    have h₃ : |normalized Γ F t z| * (C * bracket z.2) ≤ D*C * majorant K (F t) z := by
      refine h₂.trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (majorant_dom hk hf) (mul_nonneg hD hC)
    simp only [norm_mul,Real.norm_eq_abs]
    exact ⟨(mul_le_mul_of_nonneg_left (hi.trans
      (le_mul_of_one_le_right hC (bracket_one _))) (abs_nonneg _)).trans h₃,
      (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans h₃⟩
  · simp only [(hz hk).1, (hz hk).2,mul_zero,norm_zero]
    exact ⟨mul_nonneg (mul_nonneg hD hC) (majorant_nonneg _ _ _),
      mul_nonneg (mul_nonneg hD hC) (majorant_nonneg _ _ _)⟩

/-- Integrability of the two terms that use the normalised density. -/
theorem probe_int (h : MildData ε T U B F) (hn : Bounded Γ γ) (hp : Probe ε p q) :
    (∀ t ∈ Icc 0 U, Integrable (fun z => normalized Γ F t z * p t z) (volume.prod volume)) ∧
    Integrable (fun z : ℝ × Phase => normalized Γ F z.1 z.2 * q z.1 z.2) (slab 0 U) := by
  obtain ⟨A,K,hK,hb⟩ := h.probe_dom hn hp
  have hc := h.normalized_cont hn
  constructor
  · intro t ht
    have hei : Continuous (fun z : Phase => (t,z)) := by fun_prop
    have he := (hc.mul hp.continuous.continuousOn).comp_continuous hei
      (fun _ => ⟨ht,mem_univ _⟩)
    exact ((h.majorant_slice hK ht).const_mul A).mono' he.aestronglyMeasurable
      (ae_of_all _ fun z => (hb _ ht z).1)
  · refine ((h.majorant_int hK).const_mul A).mono'
      (continuous_meas (hc.mul hp.derivative_cont.continuousOn)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    exact (hb _ hz z.2).2

/-- Integrability of the normalised source tested in phase space. -/
theorem source_probe (h : MildData ε T U B F) (hn : Bounded Γ γ) (hp : Probe ε p q) :
    Integrable (fun z : ℝ × Phase => (ε^2)⁻¹ * source γ F z.1 z.2 * p z.1 z.2)
      (slab 0 U) := by
  obtain ⟨C,_,_,_,hb⟩ := hp.bound
  exact ((h.source_int hn).const_mul (ε^2)⁻¹).mul_bdd (c := C)
    hp.continuous.aestronglyMeasurable (ae_of_all _ fun _ => (hb _ _).1)

end MildData

end BoltzmannBlowup.Fluid.Renormalized
