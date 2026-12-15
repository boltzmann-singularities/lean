module

public import BoltzmannBlowup.Fluid.Thermal.Approximation

/-!
# Density and current for a regular gas

Estimate (2.1) in `eq:approx` is a sum of suprema with two different
scales. The pointwise error also gives strict separation from density
one when the two endpoint values of the thermal parameter are used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular

variable {T S ε C a δ : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {ψ : Vel → ℝ} {G : ℝ → Gas}

/-- Uniform current error and second order density residual. -/
theorem Prepared.bounds (h : Prepared ε S C U θ G) (he : 0 < ε)
    (ha : a ∈ parameters ε) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    ‖current ε (G a) t x - U t x‖ ≤ C * ε ∧
    |rho (G a) t x - 1 + ε * (a * θ t x)| ≤ ε * (C * ε) := by
  have hj := h.estimate _ ha t ht x
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hj,
    (inv_mul_le_iff₀ he).mp ((le_add_of_nonneg_left (norm_nonneg _)).trans hj)⟩

/-- The sum of suprema in (2.1). The factor two accounts for taking the
supremum separately in each summand. -/
theorem Prepared.uniform (h : Prepared ε S C U θ G) (he : 0 < ε) (hS : 0 ≤ S)
    (ha : a ∈ parameters ε) :
    (⨆ t : Icc (0:ℝ) S, ⨆ x, ‖current ε (G a) t x - U t x‖) +
      ε⁻¹ * (⨆ t : Icc (0:ℝ) S, ⨆ x, |rho (G a) t x - 1 + ε * (a * θ t x)|) ≤
        (2*C) * ε := by
  have : Nonempty (Icc (0:ℝ) S) := ⟨⟨0,le_rfl,hS⟩⟩
  rw [show 2*C*ε = C*ε + C*ε by ring]
  exact add_le_add (ciSup_le fun t => ciSup_le fun x => (h.bounds he ha t.2 x).1)
    ((inv_mul_le_iff₀ he).mpr (ciSup_le fun t => ciSup_le fun x => (h.bounds he ha t.2 x).2))

/-- The sign selection at the terminal time only requires `C √ε < θ(T,0)`. -/
theorem Prepared.straddle (h : Prepared ε S C U θ G) (he : 0 < ε)
    (ht : T ∈ Icc 0 S) (hs : C * Real.sqrt ε < θ T 0) :
    1 < rho (G (-Real.sqrt ε)) T 0 ∧ rho (G (Real.sqrt ε)) T 0 < 1 := by
  have hl : -Real.sqrt ε ≤ Real.sqrt ε :=
    (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
  have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs (Real.sqrt_pos.mpr he)) he
  rw [show Real.sqrt ε * (C * Real.sqrt ε) = C * ε by
    rw [mul_left_comm, Real.mul_self_sqrt he.le]] at hm
  have h₁ := abs_le.mp (h.bounds he (a := -Real.sqrt ε) ⟨le_rfl,hl⟩ ht 0).2
  have h₂ := abs_le.mp (h.bounds he (a := Real.sqrt ε) ⟨hl,le_rfl⟩ ht 0).2
  constructor
  · linarith only [hm,h₁.1]
  · linarith only [hm,h₂.2]

/-- At the two endpoint values of a, the density changes by at least
three quarters of the leading term in §6. -/
theorem Prepared.margin (h : Prepared ε S C U θ G) (he : 0 < ε)
    (ht : T ∈ Icc 0 S) (hs : C * Real.sqrt ε ≤ θ T 0 / 4) :
    1 + 3 * θ T 0 * ε^((3:ℝ)/2) / 4 ≤ rho (G (-Real.sqrt ε)) T 0 ∧
    rho (G (Real.sqrt ε)) T 0 ≤ 1 - 3 * θ T 0 * ε^((3:ℝ)/2) / 4 := by
  have hl : -Real.sqrt ε ≤ Real.sqrt ε :=
    (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg ε)) he.le
  rw [show Real.sqrt ε * (C * Real.sqrt ε) = C * ε by
    rw [mul_left_comm, Real.mul_self_sqrt he.le]] at hm
  have h₁ := abs_le.mp (h.bounds he (a := -Real.sqrt ε) ⟨le_rfl,hl⟩ ht 0).2
  have h₂ := abs_le.mp (h.bounds he (a := Real.sqrt ε) ⟨hl,le_rfl⟩ ht 0).2
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add he,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  constructor
  · linarith only [hm,h₁.1]
  · linarith only [hm,h₂.2]

end BoltzmannBlowup.Fluid.Thermal
