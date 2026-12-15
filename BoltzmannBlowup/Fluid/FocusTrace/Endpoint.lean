module

public import BoltzmannBlowup.Fluid.FocusTrace.Pulse
public import BoltzmannBlowup.Fluid.FocusTrace.Transfer

/-!
# The isolated failure of velocity integrability at the trace

The weighted phase trace of `th:main` is compatible with divergence of
a velocity integral at a single point. The real-valued Bochner integral
is only used on slices where it is integrable. Here we characterize those
slices, for the number density and for the first absolute moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

open Pulse

variable {T t : ℝ} {b : Bool} {F : Gas} {x : Vel}

/-- The first moment grows on both branches. -/
theorem first_growth (b : Bool) : 0 < growth (densityPower b) 1 := by
  unfold growth κ
  rw [Nat.cast_one,mul_one]
  linarith only [densityPower_upper b]

/-- Infinite central density on the concentrating branch. -/
theorem Slices.mass_top (h : Slices T false F) :
    (∫⁻ v, ENNReal.ofReal (F T 0 v)) = ⊤ := by
  simpa only [Infinite,weighted,pow_zero,one_mul] using
    h.terminal 0 (by norm_num [growth, densityPower])

/-- Infinite absolute first velocity moment, even in the bounded-density branch. -/
theorem Slices.first_top (h : Slices T b F) :
    (∫⁻ v, ENNReal.ofReal (‖v‖ * F T 0 v)) = ⊤ := by
  simpa only [Infinite,weighted,pow_one] using h.terminal 1 (first_growth b)

/-- The vector moment itself fails to be Bochner integrable at the focus. -/
theorem Slices.current_not_integrable (h : Slices T b F) :
    ¬Integrable (fun v => F T 0 v • v) := by
  intro hi
  have hs : ∫⁻ v, ENNReal.ofReal (‖v‖ * F T 0 v) ≤ ∫⁻ v, ‖F T 0 v • v‖ₑ := by
    refine lintegral_mono fun v => ?_
    rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg v))
  exact (hs.trans_lt hi.hasFiniteIntegral).ne h.first_top

/-- The mass integral exists on every slice away from the focus. -/
theorem Slices.density_integrable (h : Slices T b F) (ht : t ∈ Icc 0 T)
    (hx : t ≠ T ∨ x ≠ 0) : Integrable (F t x) := by
  have hi := h.finite t ht x hx 0 (by norm_num)
  unfold weighted at hi
  simpa only [pow_zero,one_mul] using hi

/-- The exceptional space-time point for the velocity moment is unique. -/
theorem Slices.current_integrable_iff (h : Slices T b F) (ht : t ∈ Icc 0 T) :
    Integrable (fun v => F t x v • v) ↔ t ≠ T ∨ x ≠ 0 := by
  constructor
  · intro hi
    by_contra! hh
    obtain ⟨rfl,rfl⟩ := hh
    exact h.current_not_integrable hi
  intro hx
  have hm := h.density_integrable ht hx
  have hv := h.finite _ ht x hx 1 le_rfl
  refine hv.mono (hm.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (.of_forall fun v => ?_)
  rw [weighted,pow_one,norm_mul,norm_norm,norm_smul,mul_comm]

/-- The only exceptional density slice is the concentrating point on
the first branch. On the bounded branch its density is exactly one. -/
theorem Slices.density_integrable_iff (h : Slices T b F)
    (hn : b = true → Integrable (F T 0)) (ht : t ∈ Icc 0 T) :
    Integrable (F t x) ↔ (t ≠ T ∨ x ≠ 0) ∨ b = true := by
  constructor
  · intro hi
    by_contra! hh
    obtain ⟨⟨rfl,rfl⟩,hb⟩ := hh
    cases b
    · exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.hasFiniteIntegral).ne h.mass_top
    exact hb rfl
  rintro (hx|hb)
  · exact h.density_integrable ht hx
  by_cases hx : t ≠ T ∨ x ≠ 0
  · exact h.density_integrable ht hx
  push Not at hx
  obtain ⟨rfl,rfl⟩ := hx
  exact hn hb

/-- Infinite central density on the concentrating branch. -/
theorem Observed.mass_top (h : Observed T false F) :
    (∫⁻ v, ENNReal.ofReal (F T 0 v)) = ⊤ :=
  h.slices.mass_top

/-- Infinite absolute first velocity moment, even in the bounded-density branch. -/
theorem Observed.first_top (h : Observed T b F) :
    (∫⁻ v, ENNReal.ofReal (‖v‖ * F T 0 v)) = ⊤ :=
  h.slices.first_top

/-- The vector moment itself fails to be Bochner integrable at the focus. -/
theorem Observed.current_not_integrable (h : Observed T b F) :
    ¬Integrable (fun v => F T 0 v • v) :=
  h.slices.current_not_integrable

/-- The mass integral exists on every slice away from the focus. -/
theorem Observed.density_integrable (h : Observed T b F) (ht : t ∈ Icc 0 T)
    (hx : t ≠ T ∨ x ≠ 0) : Integrable (F t x) :=
  h.slices.density_integrable ht hx

/-- The exceptional space-time point for the velocity moment is unique. -/
theorem Observed.current_integrable_iff (h : Observed T b F) (ht : t ∈ Icc 0 T) :
    Integrable (fun v => F t x v • v) ↔ t ≠ T ∨ x ≠ 0 :=
  h.slices.current_integrable_iff ht

/-- The only exceptional density slice is the concentrating point on
the first branch. On the bounded branch its density is exactly one. -/
theorem Result.density_integrable_iff (h : Result T b F) (ht : t ∈ Icc 0 T) :
    Integrable (F t x) ↔ (t ≠ T ∨ x ≠ 0) ∨ b = true :=
  h.slices.density_integrable_iff (fun hb => (h.normalized hb).1) ht

/-- The central absolute first moment grows at a two-sided rate depending
on the branch, before reaching infinity at time T. -/
theorem Observed.first_rate (h : Observed T b F) :
    Law T ((1+κ-densityPower b)/α) (fun t => ∫ v, ‖v‖ * F t 0 v) := by
  have hh := h.rates 1 le_rfl (first_growth b)
  unfold moment at hh
  simpa only [weighted,pow_one,exponent,growth,Nat.cast_one,mul_one] using hh

/-- The density and the loss of classical time regularity have the same
positive exponent on the concentrating branch. -/
theorem Result.concentration_rates (h : Result T false F) :
    Law T (1/(256*α)) (fun t => rho F t 0) ∧
      Law T (1/(256*α)) (fun t => -deriv (fun s => F s 0 0) t) := by
  have he : 1/(256*α) = exponent false 0 := by
    simp only [exponent,growth,Nat.cast_zero,mul_zero,zero_sub,densityPower,
      Bool.false_eq_true,ite_false]
    ring
  rw [he]
  exact ⟨h.density,h.derivative rfl⟩

end BoltzmannBlowup.Fluid.FocusTrace
