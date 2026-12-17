module

public import Landau.Diffusion.Change
public import Landau.Kernel.Bounds

/-!
# Pointwise bounds for unscaled differentiated convolutions

The steps after `eq:Hj` in §4.4 and §4.5 use an input bounded by a
multiple of P times an incoming power of D plus an error depending
only on the remaining time. `majorise_convolution` retains absolute
integrability and the separate factors Hⱼ* and Λ for the two parts.
The specialisations cover both a single entry and the trace.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

/-- A numerical constant for the undifferentiated kernel estimate. -/
def baseCost : ℝ := 2 * Kernel.logConstant

/-- Positivity of the numerical kernel bound. -/
theorem baseCost_pos : 0 < baseCost := mul_pos zero_lt_two Kernel.logConstant_pos

/-- A coarse potential estimate using one full logarithm. -/
theorem potential_le_log {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    potential s y v ≤ baseCost * Lambda s := by
  refine (potential_le_quarter hs y v).trans (mul_le_mul_of_nonneg_left ?_ baseCost_pos.le)
  exact (rpow_le_rpow_of_exponent_le (Kernel.one_le_Lambda hs)
    (show (1 / 4 : ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one _)

/-- The two-part integral bound used for coefficients and their remainders. -/
theorem majorise_convolution {s A B : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase)
    {j : ℕ} (hj : j ∈ Icc (1 : ℕ) 3) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F : Vel → ℝ} (hm : Measurable F)
    (hf : ∀ u, |F u| ≤ coulomb s q.1 q.2 u * (A * D (bracket (q.2 - u)) ^ j + B)) :
    Integrable F ∧ |∫ u, F u| ≤ A * (32 * π * Hstar j s) + B * (baseCost * Lambda s) := by
  have h₀ : Kernel.Bound (coulomb s q.1 q.2) (baseCost * Lambda s) :=
    ⟨coulomb_nonneg _ _ _, coulomb_integrable hs.1 _ _, potential_le_log hs _ _⟩
  have h₁ := (Kernel.weighted_bound hs.1 q.1 q.2 hj).mul hA
  have hi := (h₁.add (h₀.mul hB)).integrable
  have h₂ : Integrable F := hi.mono' hm.aestronglyMeasurable (.of_forall fun u => by
    rw [Real.norm_eq_abs]
    exact (hf u).trans_eq (by ring))
  exact ⟨h₂, abs_integral_le_integral_abs.trans ((integral_mono h₂.abs hi
    (fun u => (hf u).trans_eq (by ring))).trans (h₁.add (h₀.mul hB)).le)⟩

/-- Entrywise convolution estimate for a function controlled by the
profile and one of the first three powers of its reciprocal width. -/
theorem entry_convolution {s A B : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase)
    {k : ℕ} (hk : k ∈ Icc (1 : ℕ) 3) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F : Phase → ℝ} (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ P z.1 z.2 * (A * D (bracket z.2) ^ k + B)) (i j : Fin 3) :
    Integrable (fun u => K u i j * F (shift s q u)) ∧
      |∫ u, K u i j * F (shift s q u)| ≤
        A * (32 * π * Hstar k s) + B * (baseCost * Lambda s) := by
  refine majorise_convolution hs q hk hA hB
    ((measurable_K i j).mul (hm.comp (continuous_shift s q).measurable)) ?_
  intro u
  rw [abs_mul]
  refine (mul_le_mul (abs_K_le_inv u i j) (hf (shift s q u)) (abs_nonneg _)
    (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  rw [← mul_assoc]
  rfl

/-- The corresponding scalar Coulomb integral, before the factor two
arising from the trace of the projector. -/
theorem scalar_convolution {s A B : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase)
    {k : ℕ} (hk : k ∈ Icc (1 : ℕ) 3) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F : Phase → ℝ} (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ P z.1 z.2 * (A * D (bracket z.2) ^ k + B)) :
    HasPotential (F ∘ shift s q) ∧
      |∫ u, ‖u‖⁻¹ * F (shift s q u)| ≤
        A * (32 * π * Hstar k s) + B * (baseCost * Lambda s) := by
  refine majorise_convolution hs q hk hA hB
    (measurable_norm.inv.mul (hm.comp (continuous_shift s q).measurable)) ?_
  intro u
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹)]
  refine (mul_le_mul_of_nonneg_left (hf (shift s q u)) (by positivity : 0 ≤ ‖u‖⁻¹)).trans_eq ?_
  rw [← mul_assoc]
  rfl

/-- The three time growth rates after unscaling derivatives of A. -/
def coeffRate (j : ℕ) (s : ℝ) : ℝ :=
  if j = 0 then Lambda s
  else if j = 1 then s ^ (-(1 / 2 : ℝ)) + Lambda s ^ 3
  else s⁻¹ * Lambda s ^ 3

/-- All coefficient bounds have a positive rate. -/
theorem coeffRate_pos (j : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < coeffRate j s := by
  have h := zero_lt_one.trans_le (Kernel.one_le_Lambda hs)
  have hp := hs.1
  unfold coeffRate
  split_ifs <;> positivity

/-- H₂* is at most the inverse remaining time. -/
theorem Hstar_two_le_inv {s : ℝ} (hs : 0 < s) : Hstar 2 s ≤ s⁻¹ := by
  rw [Hstar_two hs, ← one_div]
  exact one_div_le_one_div_of_le hs (le_mul_of_one_le_right hs.le
    (Real.one_le_sqrt.mpr (one_le_L (M_pos _).le)))

/-- Both terms of the coefficient estimate fit their respective rates. -/
theorem coeffRate_controls {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {j : ℕ} (hj : j ∈ Icc (1 : ℕ) 2) :
    Hstar j s ≤ coeffRate j s ∧ (s ^ (j - 1))⁻¹ * Lambda s ^ 2 * Lambda s ≤ coeffRate j s := by
  have hl := Kernel.one_le_Lambda hs
  have hl' := zero_lt_one.trans_le hl
  have hp := hs.1
  rcases (show j = 1 ∨ j = 2 by obtain ⟨_,_⟩ := hj; omega) with rfl | rfl
  · simp only [coeffRate, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, inv_one, one_mul]
    exact ⟨(Hstar_one_le hp).trans (le_add_of_nonneg_right (by positivity)), by
      rw [← pow_succ]; exact le_add_of_nonneg_left (by positivity)⟩
  · norm_num [coeffRate]
    exact ⟨(Hstar_two_le_inv hp).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hl)), le_of_eq (by ring)⟩

end Landau.Singularity
