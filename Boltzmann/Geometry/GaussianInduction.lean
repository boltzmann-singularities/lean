module

public import Boltzmann.Geometry.GaussianPropagation

/-!
# A single threshold for Gaussian estimates at all word orders

Section 4, cutoff remark in Proposition 3. The constants of lower-order
terms only determine the size of the target Gaussian. The two leading
terms are estimated with the same constants as at order zero, so the
threshold is valid for every differentiated equation.

Section 4 (`sec:construction`). See `Geometry.Gaussian.uniform`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open Set Uniqueness Initial KernelExpr

variable {p γ s T ε ε₀ τ K B D R M P N H : ℝ} {n : ℕ} {A : AngularLaw s false}
  {f : Gas} {U : WordConstants} {I : List TransportField}

/-- The two leading terms have the same polynomial cost at every order.
No uniform bound is assumed on the highest differentiated profile. -/
theorem Comparison.leading_pair (h : Comparison p γ s A U ε₀ R K M P)
    (hf : Development p γ s A U ε n T f) (hε : ε ≤ ε₀) (he : f 0 = model p ε τ 0)
    (hN : 0 < N) (hD : 0 ≤ D) (hd : Slab p T (N * ε) D (word I f)) :
    Source p γ A T (2 * K * M * N * ε ^ 2) (2 * K * P * ε * D)
      (regularQ γ (A.μn n) n 0 (word I f) f + regularQ γ (A.μn n) n 0 f (word I f)) := by
  obtain ⟨Q,_,hq⟩ := (hf.smooth.words I).bound
  have ha := hf.amplitude
  have hM := h.hM
  have hP := h.hP
  have hw := h.polynomial hf hε
  have hg := h.order_zero hf hε he
  have h₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ProductBound p t x
      (N * ε * (M * ε)) (D * (P * ε)) (word I f t x) (f t x) := by
    intro t ht x
    simpa only [mul_zero, zero_add] using
      (hd t ht x).product (hg t ht x) (mul_pos hN ha).le (mul_pos hM ha).le
        hD le_rfl (hq t ht x) (hw t ht x)
  have h₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ProductBound p t x
      (M * ε * (N * ε)) (P * ε * D) (f t x) (word I f t x) := by
    intro t ht x
    simpa only [zero_mul, add_zero] using
      (hg t ht x).product (hd t ht x) (mul_pos hM ha).le (mul_pos hN ha).le
        le_rfl hD (hw t ht x) (hq t ht x)
  have hq₁ := h.leading hf.index (by positivity) (by positivity) h₁ (word_continuous hf [])
  have hq₂ := h.leading hf.index (by positivity) (by positivity) h₂ (word_continuous hf I)
  convert hq₁.add hq₂ using 1 <;> ring

/-- A nonempty word obeys the Gaussian estimate once its commutator
remainder is controlled. -/
theorem Comparison.step (h : Comparison p γ s A U ε₀ R K M P)
    (hf : Development p γ s A U ε n T f) (hε : ε ≤ ε₀) (he : f 0 = model p ε τ 0)
    (hI : I ≠ []) (hB : 0 < B) (hH : 0 ≤ H)
    (hi : ∀ y v, |word I f 0 y v| ≤ B * ε * gaussianWeight p 0 y v)
    (hr : Source p γ A T (H * ε ^ 2) 0
      ((remainder 0 I).eval (regularQ γ (A.μn n) n) f f)) :
    Slab p T (2 * (B + R * H) * ε) 0 (word I f) := by
  have hR := h.hR
  have hM := h.hM
  have hK := h.hK
  have hP := h.hP
  have ha := hf.amplitude
  let N := 2 * (B + R * H)
  have hN : 0 < N := by unfold N; positivity
  apply remove_error hf (mul_pos hN ha).le
  intro D hD hd
  have hs : Source p γ A T (2 * K * M * N * ε ^ 2 + H * ε ^ 2) (2 * K * P * ε * D + 0)
      (commutedSource γ A n I f) := by
    rw [commutedSource, expand, ite_eq_right hI]
    exact (h.leading_pair hf hε he hN hD hd).add hr
  refine (hs.advance hf h.line (by positivity) (by positivity) hi).mono ?_ ?_
  · have hs₁ := mul_le_mul_of_nonneg_right (h.smallG ε hε) (mul_pos hN ha).le
    have hs₂ := mul_le_mul_of_nonneg_left (hε.trans h.small) (by positivity : 0 ≤ R * H * ε)
    unfold N at hs₁ ⊢
    linarith only [hs₁,hs₂]
  · linarith only [mul_le_mul_of_nonneg_right (h.smallW ε hε) hD]

/-- Propagation at all orders, simultaneously in amplitude, truncation
radius, and angular regularisation. -/
theorem Comparison.controlled (h : Comparison p γ s A U ε₀ R K M P)
    (hp : Parameters p γ s false) (I : List TransportField) :
    Controlled p γ s A U ε₀ I := by
  induction I using WellFounded.induction (measure (fun I : List TransportField => I.length)).wf with
  | h I ih =>
    by_cases hI : I = []
    · subst I
      exact ⟨M, h.hM, fun hf hε he => h.order_zero hf hε he⟩
    obtain ⟨H,hH,hr⟩ := expansion (U := U) (ε₀ := ε₀) hp A (remainder 0 I)
      (fun J hJ => ih J (hJ.trans_lt (depth_remainder 0 I hI)))
    obtain ⟨B,hB,hb⟩ := model_word p I
    have hR := h.hR
    refine ⟨2 * (B + R * H), by positivity, ?_⟩
    intro ε τ n T f hf hε he
    refine h.step hf hε he hI hB hH ?_ (hr hf hε he)
    intro y v
    rw [word_congr he I]
    exact hb ε hf.amplitude τ 0 y v

/-- The first estimate in `eq:uniform` with the Gaussian weight. -/
theorem uniform (hp : Parameters p γ s false) (A : AngularLaw s false) (U : WordConstants) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ I, Controlled p γ s A U ε₀ I := by
  obtain ⟨ε₀,hε,R,K,M,P,h⟩ := exists_comparison hp A U
  exact ⟨ε₀,hε,h.controlled hp⟩

end Boltzmann.Geometry.Gaussian
