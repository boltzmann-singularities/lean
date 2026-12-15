module

public import BoltzmannBlowup.Fluid.Moments.Chain

/-!
# Entropy identity through the focusing time

The proof in `sec:perturbation` yields the closed-interval entropy identity
and strong trace in `th:main` (i). Fubini is applied to the absolutely
integrable signed rate. The integrated local production law identifies the
dissipation without splitting infinite spatial gain and loss integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open BoltzmannBlowup.Fluid.Regular

variable {ε T U V B c D t a : ℝ} {F : Gas} {G : ℝ → Gas}

namespace Control

/-- Entropy balance at every time in the closed slab. -/
theorem identity (h : Control ε T U B c D F) (ht : t ∈ Icc 0 U) :
    entropy (F t) + (ε ^ 2)⁻¹ * (∫ s in Icc 0 t, dissipation (F s)) = entropy (F 0) := by
  have hi : Integrable (movingRate ε F)
      ((volume.restrict (Icc 0 t)).prod (volume.prod volume)) :=
    h.movingRate_int.mono_measure
      (Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2)) le_rfl)
  have he : entropy (F t) = ∫ z, density (moving ε F t) z ∂volume.prod volume :=
    (integral_flight_shear (t / ε) (density (F t))).symm
  have hs : (∫ s in Icc 0 t, ∫ z, movingRate ε F (s,z) ∂volume.prod volume) =
      -(ε ^ 2)⁻¹ * ∫ s in Icc 0 t, dissipation (F s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Mild.ae_regularTimes T t] with s hst
    exact h.movingRate_total ⟨Icc_subset_Icc le_rfl ht.2 hst.1, hst.2⟩
  have h₀ := h.entropy_finite (show (0 : ℝ) ∈ Icc 0 U from ⟨le_rfl,h.endpoint⟩)
  rw [he, integral_congr_ae (ae_of_all _ (h.chain ht)), integral_add h₀ hi.integral_prod_right,
    ← integral_prod_symm _ hi, integral_prod _ hi, hs, neg_mul, add_assoc, neg_add_cancel, add_zero]
  rfl

/-- Collect the strong trace, source integrability and entropy identity. -/
theorem trace (h : Control ε T U B c D F) : Trace ε U F where
  bounded := ⟨D + 1, add_pos_of_nonneg_of_pos h.nonneg zero_lt_one, fun t ht =>
    (h.phase t ht).widen (le_add_of_nonneg_right zero_le_one)⟩
  continuous _ ht := h.strong ht
  source := h.source
  flight := h.integrable
  mild := h.mild
  entropy_integrable _ ht := h.entropy_finite ht
  entropy_continuous := h.entropy_continuous
  production_integrable := h.production_ae
  dissipation_integrable := h.dissipation_int
  identity _ ht := h.identity ht

end Control

/-- Restrict the conclusion of the trace theorem to a shorter closed slab. -/
theorem Trace.mono (h : Trace ε U F) (ht : t ≤ U) : Trace ε t F := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht
  have hm := Measure.restrict_mono_set volume hs
  obtain ⟨K,hK,hb⟩ := h.bounded
  refine ⟨⟨K,hK,fun s hs' => hb s (hs hs')⟩, ?_,
    h.source.mono_measure (Measure.prod_mono hm le_rfl), fun y v => (h.flight y v).mono_set hs,
    fun s hs' => h.mild s (hs hs'), fun s hs' => h.entropy_integrable s (hs hs'),
    h.entropy_continuous.mono hs, ae_mono hm h.production_integrable,
    h.dissipation_integrable.mono_set hs, fun s hs' => h.identity s (hs hs')⟩
  exact fun s hs' => (h.continuous s (hs hs')).mono_left (nhdsWithin_mono _ hs)

/-- Application to every smooth regular solution, without any pulses. -/
theorem regular_trace (hε : 0 < ε) (hU : 0 ≤ U) (hUV : U ≤ V)
    (hG : RegularFamily ε V G) (ha : a ∈ parameters ε) : Trace ε U (G a) := by
  have h₁ := le_add_of_nonneg_right (a := U) zero_le_one
  obtain ⟨B,hB,hS⟩ := regular_solution hε hU h₁ hUV hG
  obtain ⟨D,_,hd⟩ := regular_phase hG
  obtain ⟨c,_,hc,_,hh⟩ := hG.gaussian
  have h : Control ε U U B c D (G a) := ⟨hS a ha, hε, hU, hU, h₁, hB, hc,
    fun t ht x v => (hh a ha t (Icc_subset_Icc le_rfl hUV ht) x v).1,
    fun t ht => hd a ha t (Icc_subset_Icc le_rfl hUV ht)⟩
  exact h.trace

/-- Uniform global phase bound and trace hypotheses for a perturbation. -/
theorem perturbation_control {δ : ℝ} {b : Bool} {H : Gas}
    (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hUV : U ≤ V) (hG : RegularFamily ε V G) (ha : a ∈ parameters ε)
    (hB : 0 < B) (hc : 0 < c) (hH : Pulse.Bounds ε T δ b H)
    (hF : Mild.Perturbation ε T U B c δ b (G a) H F) :
    (∃ D, Control ε T U B c D F) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U,
      Bound 2 (F t - G a t) (C * phaseNorm 2 (F 0 - G a 0))) := by
  obtain ⟨_,_,_,h⟩ := comparison_exists hε hT (hT.trans hTU) hU hUV hG ha hB.le hF.toSolution
  obtain ⟨C,hC,hL⟩ := h.estimate (initial_difference hH hF.initial)
  obtain ⟨A,_,hA⟩ := regular_phase hG
  refine ⟨⟨C * phaseNorm 2 (F 0 - G a 0) + A, hF.toSolution, hε, hT, hT.trans hTU,
    hU, hB.le, hc, hF.lower, ?_⟩, C,hC,hL⟩
  intro t ht
  have hh := (hL t ht).add (hA a ha t (Icc_subset_Icc le_rfl hUV ht))
  rwa [sub_add_sub_cancel] at hh

end BoltzmannBlowup.Fluid.Moments
