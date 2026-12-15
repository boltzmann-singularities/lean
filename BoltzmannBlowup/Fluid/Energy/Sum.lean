module

public import BoltzmannBlowup.Fluid.Energy.Growth

/-!
# Summing the energy inequality

For `eq:approx`, `ErrorSolution.energy_balance` supplies an absolutely
integrable rate for the discounted squared norm. The upper bound on this
rate is conditional only on the current energy, so a continuity argument
suffices to close the estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

/-- The contribution of a single spatial derivative to the energy. -/
def component (e : Gas) (l : List (Fin 3)) (t : ℝ) : ℝ :=
  ∫ z, jet l e t z ^ 2 ∂phaseVolume

/-- Decomposition into individual squares. -/
theorem energy_eq_sum (e : Gas) (t : ℝ) :
    energy (e t) = ∑ l ∈ words 6, component e l t := rfl

variable {ε S U V W : ℝ} {e : Gas}

/-- One derivative of the error satisfies the discounted scalar-product
estimate with an absolutely integrable rate. -/
theorem ErrorSolution.component_balance (h : ErrorSolution ε S U V W e)
    (hε : 0 < ε) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (l : List (Fin 3)) (hl : l.length ≤ 6) :
    ∃ R : ℝ → ℝ, IntegrableOn R (Icc 0 S) ∧
      (∀ t ∈ Icc 0 S, Real.exp (-growth U * t) * component e l t =
        component e l 0 + ∫ u in Icc 0 t, R u) ∧
      ∀ t ∈ Icc 0 S, energy (e t) ≤ 1 →
        R t ≤ Real.exp (-growth U * t) *
          (wordRate U * (energy (e t) + defect ε V W) - growth U * component e l t) := by
  obtain ⟨E, he⟩ := h.regular
  obtain ⟨p, r, hf, hd, hp⟩ := h.derivative l hl
  have hb (t : ℝ) (ht : t ∈ Icc 0 S) :
      SquareBound phaseVolume (forcing ε (jet l e) p r t)
        (forceBound ε E (microSize ε U V (count * E)) W) :=
    forcing_square ε (he.square hl ht)
      ((hp t ht).1.widen (microSize_mono ε V hU (energy_nonneg _) (he.energy_le ht))) (hp t ht).2
  have hc := (growth_pos hU).le
  have ha (t) (ht : t ∈ Icc 0 S) := he.square hl ht
  refine ⟨rate (growth U) (jet l e) (forcing ε (jet l e) p r),
    rate_integrableOn hc (he.strip hl) hf ha hb,
    fun _ ht => hd.balance hc (he.strip hl) hf ha hb ht, ?_⟩
  intro t ht hx
  refine (forcing_rate hε (he.energy_square hl ht) (hp t ht).1 (hp t ht).2 (growth U)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (microSize_le ε hU hV hW (energy_nonneg _) hx) le_rfl)
    (Real.exp_nonneg _)

/-- Summing absorbs the full energy-dependent term against the derivative
of the exponential. -/
theorem ErrorSolution.energy_balance (h : ErrorSolution ε S U V W e)
    (hε : 0 < ε) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) :
    ∃ R : ℝ → ℝ, IntegrableOn R (Icc 0 S) ∧
      (∀ t ∈ Icc 0 S, Real.exp (-growth U * t) * energy (e t) =
        energy (e 0) + ∫ u in Icc 0 t, R u) ∧
      ∀ t ∈ Icc 0 S, energy (e t) ≤ 1 → R t ≤ growth U * defect ε V W := by
  choose! R hi hb hs using h.component_balance hε hU hV hW
  refine ⟨fun t => ∑ l ∈ words 6, R l t,
    integrable_finsetSum _ fun _ hl => hi _ (mem_words.mp hl), ?_, ?_⟩
  · intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl ht.2
    rw [energy_eq_sum, energy_eq_sum, Finset.mul_sum,
      integral_finsetSum _ (fun l hl => (hi l (mem_words.mp hl)).mono_set hsub),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl => hb l (mem_words.mp hl) t ht
  · intro t ht hx
    refine (Finset.sum_le_sum (fun l hl => hs l (mem_words.mp hl) t ht hx)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← energy_eq_sum]
    have heq : ((words 6).card : ℝ) * (wordRate U * (energy (e t) + defect ε V W)) -
        growth U * energy (e t) = growth U * defect ε V W := by
      unfold growth count
      ring
    rw [heq]
    exact mul_le_of_le_one_left
      (mul_nonneg (growth_pos hU).le (defect_nonneg ε hV hW))
      (discount_le (growth_pos hU).le ht.1)

end BoltzmannBlowup.Fluid.Energy
