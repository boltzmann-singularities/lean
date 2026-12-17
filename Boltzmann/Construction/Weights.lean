module

public import Boltzmann.Construction.Difference
public import Boltzmann.Data.Transport

/-!
# The factors of V in the bilinear bound

The collision geometry reduces products of powers of the partner velocity and the
(possibly outgoing) first velocity to the single factor A_ℓ in (3.3) `eq:large`
and (3.2) `eq:ordinary`. The large-jump region admits an estimate with all
absolute values inside the three integrals.

Main declarations
* `weighted_pair`
* `absoluteLarge_le`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry
open scoped ENNReal

variable {i j l : ℕ} {p γ t K Cg Ch δ ρ : ℝ} {x v z q : Vel}

/-- Weighted control of a nonnegative velocity function at a fixed point. -/
structure VelocityBound (p : ℝ) (j : ℕ) (t : ℝ) (x : Vel) (C : ℝ) (G : Vel → ℝ) : Prop where
  /-- The bound has a nonnegative coefficient. -/
  nonneg : 0 ≤ C
  /-- The function (usually a norm) is nonnegative. -/
  positive : ∀ z, 0 ≤ G z
  /-- The weighted pointwise bound. -/
  le : ∀ z, G z ≤ C * bracket z ^ j * W p t x z

/-- Elementary control of both velocity powers in `eq:bilin`. -/
theorem paired_brackets (hij : i + j ≤ l) (hq : ‖q‖ ≤ ‖z-v‖) :
    bracket z ^ i * bracket (v+q) ^ j ≤
      bracket v ^ (i+j) * (1 + ‖z-v‖ / bracket v) ^ l := by
  have hV := bracket_pos v
  have hU := bracket_pos z
  have hV' := bracket_pos (v+q)
  have h₁ : bracket z ≤ bracket v + ‖z-v‖ := by
    simpa using bracket_add v (z-v)
  have h₂ := (bracket_add v q).trans (add_le_add_right hq (bracket v))
  have he : bracket v + ‖z-v‖ = bracket v * (1 + ‖z-v‖ / bracket v) := by
    field_simp
  have hA : 1 ≤ 1 + ‖z-v‖ / bracket v := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (bracket v + ‖z-v‖) ^ i * (bracket v + ‖z-v‖) ^ j :=
      mul_le_mul (pow_le_pow_left₀ hU.le h₁ i) (pow_le_pow_left₀ hV'.le h₂ j)
        (by positivity) (by positivity)
    _ = bracket v ^ (i+j) * (1 + ‖z-v‖ / bracket v) ^ (i+j) := by
      rw [← pow_add, he, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hij) (by positivity)

/-- Bracket powers used at the incoming velocity. -/
theorem paired_brackets_self (hij : i + j ≤ l) (v z : Vel) :
    bracket z ^ i * bracket v ^ j ≤
      bracket v ^ (i+j) * (1 + ‖z-v‖ / bracket v) ^ l := by
  simpa using paired_brackets (v := v) (z := z) (q := 0) hij (by simp)

variable {G H : Vel → ℝ} {a : ℝ → ℝ}

/-- Prefactor common to all three integrals. -/
def bilinearScale (K Cg Ch : ℝ) (l : ℕ) (p t : ℝ) (x v : Vel) : ℝ :=
  2 * K * Cg * Ch * bracket v ^ l * W p t x v

/-- Nonnegativity of the common prefactor. -/
theorem bilinearScale_nonneg (hK : 0 ≤ K) (hg : 0 ≤ Cg) (hh : 0 ≤ Ch)
    (l : ℕ) (p t : ℝ) (x v : Vel) : 0 ≤ bilinearScale K Cg Ch l p t x v := by
  have hV := bracket_pos v
  exact mul_nonneg (by positivity) (W_pos _ _ _ _).le

/-- Pointwise bound for the velocity powers, allowing the second envelope
itself as an input. This is also used for second derivatives on small jumps. -/
theorem weighted_pair_envelope (hg : VelocityBound p i t x Cg G) (hCh : 0 ≤ Ch)
    (hij : i + j ≤ l) (hq : ‖q‖ ≤ ‖z-v‖) (hK : 0 ≤ K) (γ : ℝ) :
    G z * (2 * K * ‖z-v‖ ^ γ * (Ch * bracket (v+q) ^ j * W p t x (v+q))) ≤
      bilinearScale K Cg Ch (i+j) p t x v *
        (lossWeight p γ l t x v z * (W p t x (v+q) / W p t x v)) := by
  have hW := W_pos p t x v
  have hW' := W_pos p t x (v+q)
  have hWz := W_pos p t x z
  have hCg := hg.nonneg
  have hV' := bracket_pos (v+q)
  have hb := paired_brackets hij hq
  have hu : 0 ≤ 2 * K * Cg * Ch * ‖z-v‖ ^ γ * W p t x z * W p t x (v+q) := by positivity
  refine (mul_le_mul_of_nonneg_right (hg.le z) (by positivity :
    0 ≤ 2 * K * ‖z-v‖ ^ γ * (Ch * bracket (v+q) ^ j * W p t x (v+q)))).trans ?_
  rw [bilinearScale, lossWeight_eq]
  convert mul_le_mul_of_nonneg_left hb hu using 1
  · ring
  · field_simp

/-- Combined absolute bound for loss and gain, before the azimuthal
integral is taken. -/
theorem weighted_pair (hg : VelocityBound p i t x Cg G) (hh : VelocityBound p j t x Ch H)
    (hij : i + j ≤ l) (hq : ‖q‖ ≤ ‖z-v‖) (hK : 0 ≤ K) (γ : ℝ) :
    G z * (2 * K * ‖z-v‖ ^ γ * (H v + H (v+q))) ≤
      bilinearScale K Cg Ch (i+j) p t x v *
        (lossWeight p γ l t x v z * (1 + W p t x (v+q) / W p t x v)) := by
  have hW := W_pos p t x v
  have hle (q : Vel) (hq : ‖q‖ ≤ ‖z-v‖) := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hh.le (v+q))
        (show 0 ≤ 2 * K * ‖z-v‖ ^ γ by positivity)) (hg.positive z)).trans
      (weighted_pair_envelope hg hh.nonneg hij hq hK γ)
  have h₀ := hle 0 (by simp)
  rw [add_zero, div_self hW.ne', mul_one] at h₀
  rw [mul_add, mul_add, mul_add, mul_one, mul_add]
  exact add_le_add h₀ (hle q hq)

/-- The full gain-plus-loss integrand used for absolute majorants. -/
def absolutePair (K γ : ℝ) (G H : Vel → ℝ) (v z : Vel) (ρ : ℝ) (ω : Vel) : ℝ :=
  G z * (2 * K * ‖z-v‖ ^ γ * (H v + H (v + jump v z ρ ω)))

/-- Absolute integration restricted to jumps larger than δL. -/
def absoluteLarge (μ : Measure ℝ) (δ K γ : ℝ) (G H : Vel → ℝ) (x v : Vel) : ℝ≥0∞ :=
  jumpIntegral μ v fun z ρ ω => if δ * L x v < ‖z-v‖ * ρ then
    ENNReal.ofReal (absolutePair K γ G H v z ρ ω) else 0

/-- A finite constant can be taken through the three nonnegative integrals. -/
theorem jumpIntegral_const_mul (μ : Measure ℝ) (v : Vel) (c : ℝ)
    (F : Vel → ℝ → Vel → ℝ≥0∞) :
    jumpIntegral μ v (fun z ρ ω => ENNReal.ofReal c * F z ρ ω) =
      ENNReal.ofReal c * jumpIntegral μ v F := by
  unfold jumpIntegral
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

variable {μ ν : Measure ℝ}

/-- Reduction of the absolute large-jump contribution to `eq:large`. -/
theorem absoluteLarge_le (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hg : VelocityBound p i t x Cg G) (hh : VelocityBound p j t x Ch H)
    (hij : i + j ≤ l) (hK : 0 ≤ K) (δ γ : ℝ) (v : Vel) :
    absoluteLarge μ δ K γ G H x v ≤
      ENNReal.ofReal (bilinearScale K Cg Ch (i+j) p t x v) * large μ δ p γ l t x v := by
  rw [large, ← jumpIntegral_const_mul]
  apply lintegral_mono
  intro z
  apply lintegral_mono_ae
  filter_upwards [hμ] with ρ hρ
  apply lintegral_mono_ae
  filter_upwards [ae_jump v z hρ.1.le] with ω hω
  have hs := bilinearScale_nonneg hK hg.nonneg hh.nonneg (i+j) p t x v
  split_ifs
  · rw [← ENNReal.ofReal_mul hs, ← lossWeight_eq]
    exact ENNReal.ofReal_le_ofReal (weighted_pair hg hh hij (hω.1.trans_le
      (mul_le_of_le_one_right (norm_nonneg _) hρ.2)) hK γ)
  · exact zero_le

/-- Decreasing the angular measure can only decrease `eq:large`. -/
theorem large_mono (hμ : μ ≤ ν) (δ p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    large μ δ p γ l t x v ≤ large ν δ p γ l t x v := by
  apply lintegral_mono
  intro z
  exact lintegral_mono' hμ le_rfl

/-- The excluded diagonal has zero partner volume. With a finite angular
cutoff the absolute integral can therefore use δ = 0. -/
theorem absoluteLarge_zero (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (K γ : ℝ) (G H : Vel → ℝ) (x v : Vel) :
    absoluteLarge μ 0 K γ G H x v =
      jumpIntegral μ v (fun z ρ ω => ENNReal.ofReal (absolutePair K γ G H v z ρ ω)) := by
  apply lintegral_congr_ae
  have hzv : ∀ᵐ z : Vel, z ≠ v := by simp [ae_iff]
  filter_upwards [hzv] with z hz
  apply lintegral_congr_ae
  filter_upwards [hμ] with ρ hρ
  have h : 0 < ‖z-v‖ * ρ := mul_pos (norm_sub_pos_iff.mpr hz) hρ.1
  simp only [zero_mul, ite_eq_left h]

end Boltzmann
