module

public import Boltzmann.Limit.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Continuity along characteristics in §5

Integrating the transport estimates `eq:uniform` first on the two sides
of the focus and then across it yields a common time modulus for every
phase derivative along trajectories with bounded speed.

Equation (4.6) (`eq:uniform`). See `TransportBounds.increments` and `PhaseIncrements.modulus`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory

variable {F : ℕ → Gas}

private theorem subinterval_integrable {M : ℝ → ℝ} (hM : IntegrableOn M (Icc 0 2))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) :
    IntervalIntegrable M volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr <|
    hM.mono_set (Icc_subset_Icc hs ht)

/-- Integrate a derivative estimate on either side of the focus and glue by continuity. -/
theorem norm_sub_le_integral_across_focus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {M : ℝ → ℝ} {s t : ℝ}
    (hc : ContinuousOn g (Icc 0 2)) (hM : IntegrableOn M (Icc 0 2))
    (hbound : ∀ u ∈ Ioo (0 : ℝ) 2, u ≠ 1 → DifferentiableAt ℝ g u ∧ ‖deriv g u‖ ≤ M u)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) : ‖g t - g s‖ ≤ ∫ r in s..t, M r := by
  have side (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
      (h₁ : b ≤ 1 ∨ 1 ≤ a) : ‖g b - g a‖ ≤ ∫ u in a..b, M u := by
    have hg (u : ℝ) (hu : u ∈ Ioo a b) :
        DifferentiableAt ℝ g u ∧ ‖deriv g u‖ ≤ M u := by
      apply hbound u (Ioo_subset_Ioo ha hb hu)
      rcases h₁ with h₁ | h₁
      · exact (hu.2.trans_le h₁).ne
      · exact (h₁.trans_lt hu.1).ne'
    exact norm_sub_le_integral_of_norm_deriv_le_of_le hab
      (hc.mono (Icc_subset_Icc ha hb))
      (fun u hu => (hg u hu).1.differentiableWithinAt)
      (.of_forall fun u hu => (hg u hu).2) (subinterval_integrable hM ha hab hb)
  by_cases h₁ : t ≤ 1 ∨ 1 ≤ s
  · exact side s t hs hst ht h₁
  push Not at h₁
  have h₂ : (1 : ℝ) ≤ 2 := by norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (subinterval_integrable hM hs h₁.2.le h₂)
    (subinterval_integrable hM zero_le_one h₁.1.le ht), add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub (g t) (g 1) (g s)).trans <|
    add_le_add (side 1 t zero_le_one h₁.1.le ht (.inr le_rfl))
      (side s 1 hs h₁.2.le h₂ (.inl le_rfl))

/-- The common transport majorant controls increments even when the time interval
contains the focus. -/
theorem TransportBounds.increments (h : TransportBounds F) : PhaseIncrements F := by
  intro j R hR
  obtain ⟨M, hM, hbound⟩ := h.derivative j R hR
  refine ⟨M, hM, ?_⟩
  intro n y v hv s t hs hst ht
  exact norm_sub_le_integral_across_focus (h.continuous j n y v) hM
    (hbound n y v hv) hs hst ht

/-- A single continuous primitive controls time oscillation at bounded velocity. -/
theorem PhaseIncrements.modulus (h : PhaseIncrements F) (j : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 2) ∧
      ∀ (n : ℕ) (y v : Vel), ‖v‖ ≤ R → ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2,
      ‖phaseAlong j (F n) y v t - phaseAlong j (F n) y v s‖ ≤ |A t - A s| := by
  obtain ⟨M, hM, hbound⟩ := h j R hR
  let A (t : ℝ) := ∫ a in (0 : ℝ)..t, M a
  refine ⟨A, ?_, ?_⟩
  · have h02 : (0 : ℝ) ≤ 2 := by norm_num
    rw [← uIcc_of_le h02] at hM ⊢
    exact intervalIntegral.continuousOn_primitive_interval hM
  intro n y v hv s hs t ht
  have hle (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 2) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 2)
      (hab : a ≤ b) : ‖phaseAlong j (F n) y v b - phaseAlong j (F n) y v a‖ ≤ |A b - A a| := by
    apply le_trans _ (le_abs_self _)
    unfold A
    rw [intervalIntegral.integral_interval_sub_left
      (subinterval_integrable hM le_rfl hb.1 hb.2)
      (subinterval_integrable hM le_rfl ha.1 ha.2)]
    exact hbound n y v hv a b ha.1 hab hb.2
  rcases le_total s t with hst | hts
  · exact hle s hs t ht hst
  · rw [norm_sub_rev, abs_sub_comm]
    exact hle t ht s hs hts

end Boltzmann
