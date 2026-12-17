module

public import Boltzmann.Geometry.GaussianExpansion

/-!
# Uniform Gaussian estimates in the cutoff case

Section 4, optional strengthening of Proposition 3. First propagate the
Gaussian estimate at order zero. For each nonempty word the commutator
has only two leading occurrences of that word. The same amplitude
threshold contracts the polynomial error at every order.

Section 4 (`sec:construction`). See `Geometry.Gaussian.Comparison` and
`Geometry.Gaussian.exists_comparison`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set Uniqueness Initial KernelExpr

variable {p γ s T ε ε₀ τ K B D R M P : ℝ} {n : ℕ} {A : AngularLaw s false}
  {f : Gas} {U : WordConstants}

/-- The constants and smallness assumptions used at every order. -/
structure Comparison (p γ s : ℝ) (A : AngularLaw s false) (U : WordConstants)
    (ε₀ R K M P : ℝ) : Prop where
  /-- Uniform bound for the time integral. -/
  line : LineBound (rate p γ A) R
  /-- Leading constant of the regularised kernel. -/
  leading : Bilinear p γ A 0 K
  /-- Initial Gaussian bound at order zero. -/
  initial : ∀ ε : ℝ, 0 < ε → ∀ (τ : ℝ) (x v : Vel),
    |model p ε τ 0 x v| ≤ M/2 * ε * gaussianWeight p 0 x v
  /-- Polynomial bound at order zero. -/
  polynomial : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
    Development p γ s A U ε n T f → ε ≤ ε₀ →
    ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t (P * ε) f
  /-- Positivity of the line bound. -/
  hR : 0 < R
  /-- Positivity of the kernel estimate. -/
  hK : 0 < K
  /-- Positivity of the Gaussian constant. -/
  hM : 0 < M
  /-- Positivity of the polynomial constant. -/
  hP : 0 < P
  /-- The leading terms consume at most half of the Gaussian allowance. -/
  smallG : ∀ ε, ε ≤ ε₀ → 4 * R * K * M * ε ≤ 1
  /-- Integration halves the polynomial error. -/
  smallW : ∀ ε, ε ≤ ε₀ → 4 * R * K * P * ε ≤ 1
  /-- Higher-order errors are quadratic in the amplitude. -/
  small : ε₀ ≤ 1

/-- A common positive threshold from the polynomial cutoff estimate,
the line bound, and the initial Gaussian. -/
theorem exists_comparison (hp : Parameters p γ s false) (A : AngularLaw s false)
    (U : WordConstants) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ R K M P, Comparison p γ s A U ε₀ R K M P := by
  obtain ⟨R,hR,hr⟩ := line_bound hp A
  obtain ⟨K,hK,hk⟩ := exists_bilinear hp A 0
  obtain ⟨B,hB,hb⟩ := model_word p []
  obtain ⟨E,hE,hu⟩ := Cutoff.uniform hp A U
  obtain ⟨P,hP,hp'⟩ := hu []
  let M := 2 * B
  have hM : 0 < M := mul_pos two_pos hB
  let ε₀ := min (min 1 E) (min (1 / (4 * R * K * M)) (1 / (4 * R * K * P)))
  have he : 0 < ε₀ := by unfold ε₀; positivity
  have hl := min_le_left (min 1 E) (min (1 / (4 * R * K * M)) (1 / (4 * R * K * P)))
  have hs := min_le_right (min 1 E) (min (1 / (4 * R * K * M)) (1 / (4 * R * K * P)))
  refine ⟨ε₀,he,R,K,M,P,hr,hk,?_,?_,hR,hK,hM,hP,?_,?_,hl.trans (min_le_left _ _)⟩
  · intro ε hε τ x v
    rw [show M / 2 = B by unfold M; ring]
    exact hb ε hε τ 0 x v
  · exact fun hf hε => hp' hf (hε.trans (hl.trans (min_le_right _ _)))
  · exact fun _ hε => (le_div_iff₀' (by positivity)).mp (hε.trans (hs.trans (min_le_left _ _)))
  · exact fun _ hε => (le_div_iff₀' (by positivity)).mp (hε.trans (hs.trans (min_le_right _ _)))

/-- The quadratic order-zero term improves a fixed Gaussian bound while
halving the polynomial error. -/
theorem Comparison.order_zero (h : Comparison p γ s A U ε₀ R K M P)
    (hf : Development p γ s A U ε n T f) (hε : ε ≤ ε₀) (he : f 0 = model p ε τ 0) :
    Slab p T (M * ε) 0 f := by
  have hM := h.hM
  have hK := h.hK
  have hP := h.hP
  have ha := hf.amplitude
  have hi (y v : Vel) : |word [] f 0 y v| ≤ M / 2 * ε * gaussianWeight p 0 y v := by
    rw [word_nil, he]
    exact h.initial ε ha τ y v
  apply remove_error (I := []) hf (by positivity)
  intro D hD hd
  have hw := h.polynomial hf hε
  have hp : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ProductBound p t x (M * ε * (M * ε)) (P * ε * D + D * (P * ε)) (f t x) (f t x) :=
    fun t ht x => (hd t ht x).product (hd t ht x) (by positivity) (by positivity)
      hD hD (hw t ht x) (hw t ht x)
  have hs : Source p γ A T (K * (M * ε * (M * ε))) (K * (P * ε * D + D * (P * ε)))
      (commutedSource γ A n [] f) :=
    h.leading hf.index (by positivity) (by positivity) hp (word_continuous hf [])
  refine (hs.advance hf h.line (by positivity) (by positivity) hi).mono ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right (h.smallG ε hε) (mul_pos hM ha).le,
      mul_pos hM ha]
  · linarith only [mul_le_mul_of_nonneg_right (h.smallW ε hε) hD]

end Boltzmann.Geometry.Gaussian
