module

public import Landau.Bernstein.Energy

/-!
# Absorbing the commutator gradients

This is the last pointwise step of §3.2 for `eq:norm` and its
higher-order analogue in §3.3. The hypotheses of `energy_peak_estimate`
use only upper bounds on the normalised residuals, including the term
√Λ Gₖ from `eq:CS`. The proof absorbs this term into the negative
diffusion squares by completing the square.
-/

@[expose] public section
noncomputable section
open scoped ContDiff

namespace Landau.Bernstein

/-- The numerical loss in passing from the components to Sₖ. -/
def peakFactor (k : ℕ) (C : ℝ) : ℝ :=
  1 + 2 * ((Fintype.card (Index k) : ℝ) * C) + ((Fintype.card (Index k) : ℝ) * C) ^ 2

/-- A positive comparison constant, including when C vanishes. -/
theorem peakFactor_pos (k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < peakFactor k C := by
  unfold peakFactor
  positivity

private theorem absorb_squares {a ε L G C : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (N : ℝ) :
    N * (2 * a * (ε * C * (L * (1 + a) + Real.sqrt L * Real.sqrt G))) - 2 * ε * G ≤
      (1 + 2 * (N * C) + (N * C) ^ 2) * ε * L * (a ^ 2 + a) := by
  have he : 2 * (N * C * a * Real.sqrt L) * Real.sqrt G ≤ (N * C * a) ^ 2 * L + G := by
    have h := sq_nonneg (N * C * a * Real.sqrt L - Real.sqrt G)
    rw [sub_sq, mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hG] at h
    linarith only [h]
  have h1 := mul_le_mul_of_nonneg_left he hε
  have h2 : 0 ≤ ε * L * (a ^ 2 + a + (N * C) ^ 2 * a) := by positivity
  have h3 := mul_nonneg hε hG
  linarith only [h1, h2, h3]

/-- Amplitude-independent measure of the possible loss of one derivative.
The same expression handles both the low and the higher order estimates. -/
def envelope (L a G : ℝ) : ℝ := L * (1 + a) + Real.sqrt L * Real.sqrt G

/-- Nonnegativity of the envelope. -/
theorem envelope_nonneg {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (G : ℝ) :
    0 ≤ envelope L a G := by unfold envelope; positivity

/-- At a spatial maximum the negative diffusion squares absorb the gradient
terms of the commutator. The last factor contains a linear and a quadratic
term in the comparison height. -/
theorem energy_peak_estimate {k : ℕ} {s a ε C : ℝ} {A : Mat} {H V : Phase → ℝ} {q : Phase}
    (hs : 0 ≤ s) (hL : 0 ≤ Lambda s) (hε : 0 ≤ ε) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hA : A.PosSemidef) (hH : ContDiff ℝ ∞ H)
    (hmax : ∀ p, energy k s H p ≤ energy k s H q) (hq : energy k s H q ≤ a ^ 2)
    (hr : ∀ ⦃n : ℕ⦄, n ≤ k → ∀ I : Word n, |residual I ε s A H V q| ≤
      ε * C * envelope (Lambda s) a (dissipation k s A H q)) :
    energyDt k s H V q ≤ peakFactor k C * ε * Lambda s * (a ^ 2 + a) := by
  let b := ε * C * envelope (Lambda s) a (dissipation k s A H q)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hε hC) (envelope_nonneg hL ha _)
  have hu (i : Index k) :
      2 * component i.2 s H q * residual i.2 ε s A H V q -
        2 * damping (wCount i.2) s q * component i.2 s H q ^ 2 ≤ 2 * a * b := by
    have hd := damping_nonneg (wCount i.2) hs q
    refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_component_le (index_le i) i.2 ha hq)
      (by norm_num)) (hr (index_le i) i.2) (abs_nonneg _) (by positivity)
  have hdiff := diffuse_nonpos_of_max hA s ((energy_smooth k hs hH).of_le (by simp)) hmax
  have hd := mul_nonpos_of_nonneg_of_nonpos hε hdiff
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc
    _ ≤ energyDt k s H V q - ε * diffuse s A (energy k s H) q := by linarith only [hd]
    _ ≤ (Fintype.card (Index k) : ℝ) * (2 * a * b) - 2 * ε * dissipation k s A H q := by
      rw [energy_identity k hs hA hH V ε q]
      exact sub_le_sub_right hsum _
    _ ≤ _ := absorb_squares ha hε hL (dissipation_nonneg hA k s H q) _

end Landau.Bernstein
