module

public import Boltzmann.Geometry.GaussianAdvance

/-!
# The commutator expansion with Gaussian bounds

In Proposition 3, each term below the leading orders has both factors
already bounded by the Gaussian. The following induction is uniform in
the inverse truncation radius and the regularisation index.

Section 4 (`sec:construction`). See `Geometry.Gaussian.Controlled` and
`Geometry.Gaussian.expansion`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set Uniqueness Initial KernelExpr

variable {p γ s T ε ε₀ τ K B D : ℝ} {n j : ℕ} {A : AngularLaw s false}
  {f g : Gas} {U : WordConstants}

/-- A constant for arbitrary input pairs at the same radial order. -/
def Bilinear (p γ : ℝ) {s : ℝ} (A : AngularLaw s false) (j : ℕ) (K : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {f g : Gas} {T B D : ℝ}, 0 ≤ B → 0 ≤ D →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ProductBound p t x B D (f t x) (g t x)) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x, Continuous (g t x)) →
    Source p γ A T (K * B) (K * D) (regularQ γ (A.μn n) n j f g)

/-- The leading constant is independent of the transport word length. -/
theorem exists_bilinear (hp : Parameters p γ s false) (A : AngularLaw s false) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ Bilinear p γ A j K := by
  obtain ⟨K,hK,h⟩ := regular_bound hp A j
  refine ⟨K,hK,?_⟩
  intro n hn f g T B D hB hD hb hc t ht x v
  exact h hn hB hD (hb t ht x) (hc t ht x) v

/-- Continuity at fixed position for a regularised word. -/
theorem word_continuous (hf : Development p γ s A U ε n T f)
    (I : List TransportField) : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, Continuous (word I f t x) :=
  fun _ ht _ => (word_contDiff (hf.smooth.smooth _ ht) I).continuous.comp
    (continuous_const.prodMk continuous_id)

/-- A uniform Gaussian conclusion at one word. -/
def Controlled (p γ s : ℝ) (A : AngularLaw s false) (U : WordConstants)
    (ε₀ : ℝ) (I : List TransportField) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ {ε τ : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
    Development p γ s A U ε n T f → ε ≤ ε₀ → f 0 = model p ε τ 0 →
    Slab p T (B * ε) 0 (word I f)

/-- The complete commutator estimate when all its input words obey
Gaussian bounds. The result also applies to the lower-order remainder. -/
theorem expansion (hp : Parameters p γ s false) (A : AngularLaw s false)
    (P : KernelExpr)
    (hb : ∀ I : List TransportField, I.length ≤ P.depth → Controlled p γ s A U ε₀ I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ε τ : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
      Development p γ s A U ε n T f → ε ≤ ε₀ → f 0 = model p ε τ 0 →
      Source p γ A T (D * ε ^ 2) 0 (P.eval (regularQ γ (A.μn n) n) f f) := by
  induction P with
  | term j I J =>
    obtain ⟨C,hC,hc⟩ := hb I (le_max_left _ _)
    obtain ⟨D,hD,hd⟩ := hb J (le_max_right _ _)
    obtain ⟨K,hK,hk⟩ := exists_bilinear hp A j
    refine ⟨K*C*D, by positivity, ?_⟩
    intro ε τ n T f hf hε he
    have hg := hc hf hε he
    have hh := hd hf hε he
    have hε' := hf.amplitude
    have hpair : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
        ProductBound p t x (C * ε * (D * ε)) 0 (word I f t x) (word J f t x) := by
      intro t ht x z w
      have h₁ := hg t ht x z
      have h₂ := hh t ht x w
      simp only [zero_mul, add_zero] at h₁ h₂ ⊢
      exact (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq (by ring)
    have h := hk hf.index (by positivity) le_rfl hpair (word_continuous hf J)
    rw [mul_zero, show K * (C * ε * (D * ε)) = K*C*D * ε ^ 2 by ring] at h
    exact h

  | add P Q ihp ihq =>
    obtain ⟨C,hC,hc⟩ := ihp (fun I hI => hb I (le_max_of_le_left hI))
    obtain ⟨D,hD,hd⟩ := ihq (fun I hI => hb I (le_max_of_le_right hI))
    refine ⟨C+D,by positivity,?_⟩
    intro ε τ n T f hf hε he
    simpa only [add_mul, add_zero, eval] using (hc hf hε he).add (hd hf hε he)
  | smul c P ih =>
    obtain ⟨C,hC,hc⟩ := ih hb
    refine ⟨|c| * C, by positivity, ?_⟩
    intro ε τ n T f hf hε he
    simpa only [mul_assoc, mul_zero, eval] using (hc hf hε he).smul c

end Boltzmann.Geometry.Gaussian
