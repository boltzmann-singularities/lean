module

public import BoltzmannBlowup.Fluid.LerayMicro.Defect

/-!
# Bounded renormalisations of the fluctuation

In the Leray limit in Remark 4 (`sec:conclude`), the natural
renormalisation of the density ratio is linear to first order in
the square-root fluctuation and bounded away from equilibrium.
We use only a quantitative first-order expansion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- A bounded observable of the density ratio with a quadratic
remainder after linearisation in the square root of the ratio. -/
structure Linearised (q : ℝ → ℝ) (a : ℝ) : Prop where
  /-- Borel measurability. -/
  meas : Measurable q
  /-- Control of both the observable and the Taylor remainder. -/
  bound : ∃ B > (0:ℝ), ∀ z ≥ 0, |q z| ≤ B ∧
    |q z - a * (Real.sqrt z - 1)| ≤ B * (Real.sqrt z - 1)^2

variable {a B r : ℝ} {q : ℝ → ℝ}

/-- Truncated density fluctuations have linear coefficient two. -/
theorem Linearised.of_cutoff (hm : Measurable q) (hr : 0 < r) (hB : 0 < B)
    (he : ∀ z ≥ 0, |Real.sqrt z - 1| ≤ r → q z = z-1)
    (hb : ∀ z ≥ 0, |q z| ≤ B) : Linearised q 2 := by
  let L := B + 1 + B/r^2 + 2/r
  have hL : B ≤ L := by
    unfold L
    have h₁ : 0 ≤ B/r^2 := by positivity
    have h₂ : 0 ≤ 2/r := by positivity
    linarith only [h₁,h₂]
  refine ⟨hm,L,hB.trans_le hL,fun z hz => ⟨(hb z hz).trans hL,?_⟩⟩
  let u := Real.sqrt z - 1
  rcases le_total |u| r with h | h
  · have h₁ : 1 ≤ L := by
      unfold L
      have h₂ : 0 ≤ B/r^2 := by positivity
      have h₃ : 0 ≤ 2/r := by positivity
      linarith only [hB,h₂,h₃]
    rw [he z hz h,show z - 1 - 2 * (Real.sqrt z - 1) = (Real.sqrt z - 1)^2 by
      linarith only [Real.sq_sqrt hz],abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) h₁
  · have h₁ := (div_mul_cancel₀ B (pow_ne_zero 2 hr.ne')).symm.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) (by positivity : 0 ≤ B/r^2))
    have h₂ : 2 * |u| ≤ 2/r * |u|^2 := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg u)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [sq_abs] at h₁ h₂
    exact (add_le_add ((hb z hz).trans h₁) h₂).trans (by
      unfold L
      linarith only [mul_nonneg (add_nonneg hB.le zero_le_one) (sq_nonneg u)])

/-- Squared bounds, preserving the gain at small amplitudes in the
second estimate. -/
theorem Linearised.estimates (h : Linearised q a) :
    ∃ D > (0:ℝ), ∀ z ≥ 0,
      q z ^ 2 ≤ D * min 1 ((Real.sqrt z - 1)^2) ∧
      (q z - a * (Real.sqrt z - 1))^2 ≤
        D * ((Real.sqrt z - 1)^2 * min 1 ((Real.sqrt z - 1)^2)) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨2*(B^2+a^2),by positivity,fun z hz => ?_⟩
  let u := Real.sqrt z - 1
  obtain ⟨hl,he⟩ := hb z hz
  have hq := pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hd := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hq hd
  change q z ^ 2 ≤ _ * min 1 (u^2) ∧ (q z-a*u)^2 ≤ _ * (u^2 * min 1 (u^2))
  change (q z - a*u)^2 ≤ (B*u^2)^2 at hd
  rcases le_total (u^2) 1 with hu | hu
  · rw [min_eq_right hu]
    have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg (B*u))
    exact ⟨by linarith only [hd,hm,sq_nonneg (q z-2*a*u)],
      by linarith only [hd,sq_nonneg (B*u^2),sq_nonneg (a*u^2)]⟩
  · rw [min_eq_left hu]
    have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg B)
    exact ⟨by linarith only [hq,sq_nonneg B,sq_nonneg a],
      by linarith only [hq,hm,sq_nonneg (q z+a*u)]⟩

/-- Error between the observable at scale ε and its linearisation
on the projected modes. -/
def difference (q : ℝ → ℝ) (a ε : ℝ) (F : Gas) : Gas := fun t x v =>
  sqrtM v * q (F t x v / M v) / ε - a * Spectral.P (fluct ε F t x) v

/-- Pointwise estimate before using the macroscopic projection. -/
theorem linear_error {ε D : ℝ} {F : Gas} {p : ST × Vel}
    (hε : 0 < ε) (hz : 0 ≤ field F p)
    (hb : ∀ z ≥ 0, (q z - a * (Real.sqrt z - 1))^2 ≤
      D * ((Real.sqrt z - 1)^2 * min 1 ((Real.sqrt z - 1)^2))) :
    (sqrtM p.2 * q (field F p / M p.2) / ε - a * field (fluct ε F) p)^2 ≤
      D * deviationCost ε (fluct ε F) p := by
  let z := field F p / M p.2
  have he : field (fluct ε F) p = sqrtM p.2 * (Real.sqrt z - 1) / ε := by
    unfold z
    rw [Real.sqrt_div' _ (M_pos _).le]
    change (Real.sqrt (field F p)-sqrtM p.2)/ε =
      sqrtM p.2 * (Real.sqrt (field F p)/sqrtM p.2 - 1)/ε
    rw [mul_sub,mul_div_cancel₀ _ (sqrtM_pos _).ne',mul_one]
  rw [deviationCost,amplitude_ratio hε,he]
  have hh := hb z (div_nonneg hz (M_pos _).le)
  have hr := mul_le_mul_of_nonneg_left hh (sq_nonneg (sqrtM p.2/ε))
  change (sqrtM p.2 * q z / ε - a * (sqrtM p.2 * (Real.sqrt z - 1) / ε))^2 ≤
    D * ((sqrtM p.2 * (Real.sqrt z - 1)/ε)^2 * min 1 ((Real.sqrt z - 1)^2))
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

end BoltzmannBlowup.Fluid.LerayMicro
