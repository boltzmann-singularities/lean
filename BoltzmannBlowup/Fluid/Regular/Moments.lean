module

public import BoltzmannBlowup.Fluid.Regular.ErrorSize

/-!
# Signed density and current estimates

The endpoint signs in `sec:regular` are obtained by taking the mass
moment of the leading fluctuation and retaining the small error. The
temperature multiplier equals one at the origin. Both density and full
current converge uniformly on the longer regular time interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannBlowup.Fluid.Regular

open Expansion (lead)

/-- A common constant converting the velocity L² error to density and
current errors. -/
def MomentBound (K : ℝ) : Prop :=
  ∀ {ε : ℝ} {g : Vel → ℝ} {u : Vel} {θ E : ℝ},
    0 < ε → Continuous g → Integrable (fun v => (g v)^2) → 0 ≤ E →
    (∫ v, (g v - sqrtM v * lead u θ v)^2) ≤ E →
    |mass (fun v => M v + ε * sqrtM v * g v) - 1 + ε * θ| ≤ K * ε * Real.sqrt E ∧
    ‖ε⁻¹ • (∫ v : Vel, (M v + ε * sqrtM v * g v) • v) - u‖ ≤ K * Real.sqrt E

/-- The Maxwellian moment estimate from the comparison profile. -/
theorem exists_momentBound : ∃ K : ℝ, 0 < K ∧ MomentBound K := Expansion.moment_comparison

/-- Signed approximation of the density and uniform approximation of
the rescaled momentum. -/
def SignedMoments (ε S : ℝ) (u : Field) (ψ : Vel → ℝ) (G : ℝ → Gas) : Prop :=
  ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x,
    |rho (G a) t x - 1 + ε * (a * ψ x)| ≤ ε * Real.sqrt ε / 2 ∧
    ‖current ε (G a) t x - u t x‖ ≤ Real.sqrt ε / 2

variable {ε S L V η C K B T δ : ℝ} {u : Field} {ψ : Vel → ℝ}
    {d : Gas} {H : ℝ → Material} {G : ℝ → Gas}

/-- The comparison error is smaller than half the endpoint thermal shift. -/
theorem ApproximateData.moments (h : ApproximateData ε S L V η u ψ d)
    (hε : 0 < ε) (hc : Energy.Comparison S L C) (hk : MomentBound K)
    (ha : Accurate C K V η ε) (he : Evolution ε S B d H) :
    SignedMoments ε S u ψ (fun a => physical ε (H a)) := by
  intro a hmem t ht x
  obtain ⟨hg,hd⟩ := h.compare hε hc ha.1 ⟨ht.1.trans ht.2,le_rfl⟩
    he.nonneg (he.sample a hmem) ht x
  have hh := hk (u := u t x) (θ := a * ψ x) hε ((he.mild a hmem).fluctuation_cont ht x)
    hg.int hd.nonneg hd.le
  have hle := ha.2 a hmem
  have hf := funext (physical_expand hε (H a) t x)
  simp only [rho,current,hf]
  refine ⟨hh.1.trans ?_,hh.2.trans hle⟩
  rw [mul_comm K ε,mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hle hε.le

/-- Uniform approximation of density and full current. -/
theorem SignedMoments.approx (h : SignedMoments ε S u ψ G)
    (hε : 0 < ε) (hψ : ∀ x, |ψ x| ≤ 1)
    (hs : ε * Real.sqrt ε / 2 + ε * Real.sqrt ε ≤ δ ∧ Real.sqrt ε / 2 ≤ δ)
    (a : ℝ) (ha : a ∈ parameters ε) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Vel) :
    |rho (G a) t x - 1| ≤ δ ∧ ‖current ε (G a) t x - u t x‖ ≤ δ := by
  obtain ⟨hρ,hj⟩ := h a ha t ht x
  refine ⟨le_trans ?_ hs.1,hj.trans hs.2⟩
  have h₀ : |ε * (a * ψ x)| ≤ ε * Real.sqrt ε := by
    rw [abs_mul,abs_of_pos hε,abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hψ x)).trans
      (parameter_abs ha)) hε.le
  exact (by simpa only [add_sub_cancel_right] using
    (abs_sub _ _).trans (add_le_add hρ h₀))

/-- At negative temperature parameter, the density exceeds one by
a strictly positive margin at the focus point. -/
theorem SignedMoments.above (h : SignedMoments ε S u ψ G)
    (hT : T ∈ Icc 0 S) (hψ : ψ 0 = 1) :
    1 + ε * Real.sqrt ε / 2 ≤ rho (G (-Real.sqrt ε)) T 0 := by
  have h₁ := (h _ (parameter_ends ε).1 T hT 0).1
  rw [hψ,mul_one,mul_neg] at h₁
  linarith only [(abs_le.mp h₁).1]

/-- At positive temperature parameter, the density is strictly below one
at the focus point. -/
theorem SignedMoments.below (h : SignedMoments ε S u ψ G)
    (hT : T ∈ Icc 0 S) (hψ : ψ 0 = 1) :
    rho (G (Real.sqrt ε)) T 0 ≤ 1 - ε * Real.sqrt ε / 2 := by
  have h₁ := (h _ (parameter_ends ε).2 T hT 0).1
  rw [hψ,mul_one] at h₁
  linarith only [(abs_le.mp h₁).2]

end BoltzmannBlowup.Fluid.Regular
