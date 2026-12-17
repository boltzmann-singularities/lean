module

public import Boltzmann.Geometry.GaussianInduction
public import Boltzmann.Geometry.GaussianEnvelope
public import Boltzmann.Construction.Model
public import Boltzmann.Construction.Family

/-!
# Gaussian variant of Proposition 3

Under Grad's angular cutoff, Section 4 notes that the weight W in
`eq:uniform` (4.6) can be replaced by the half Gaussian in the transported
position. The theorem `regularized` supplies existence, a common
characteristic weight and all three inequalities. The threshold is fixed
before the order of differentiation, the regularisation and the velocity
truncation. Inverse radius zero recovers the original datum.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open Set Initial KernelExpr

variable {p γ s ε τ ε₀ : ℝ} {A : AngularLaw s false} {U : WordConstants} {n : ℕ}
  {f : Gas}

/-- The three bounds of `eq:uniform`, with the Gaussian envelope.
The middle estimate includes the actual derivative and covers the
endpoints using the one-sided derivative. -/
def Bounds (p ε τ C : ℝ) (I : List TransportField) (f E : Gas) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
  |word I f t x v| ≤ C * ε * gaussianWeight p t x v ∧
  (∃ a : ℝ, HasDerivWithinAt (fun r => word I f r (x - t • v + r • v) v) a (Icc 0 2) t ∧
    |a| ≤ C * ε ^ 2 * E t x v * gaussianWeight p t x v) ∧
  |word I (f - model p ε τ) t x v| ≤ C * ε ^ 2 * gaussianWeight p t x v

/-- Derive the remaining two estimates by the commuted equation and
integration of its source. -/
theorem bounds (hp : Parameters p γ s false) (h : ∀ I, Controlled p γ s A U ε₀ I)
    (I : List TransportField) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε τ : ℝ} {n : ℕ} {f : Gas}, Development p γ s A U ε n 2 f →
      ε ≤ ε₀ → f 0 = model p ε τ 0 → Bounds p ε τ C I f (common p γ A) := by
  obtain ⟨B,hB,hb⟩ := h I
  obtain ⟨D,hD,hd⟩ := expansion hp A (expand 0 I) (fun J _ => h J)
  obtain ⟨R,hR,hr⟩ := line_bound hp A
  let C := B + D + R * D
  have h₁ : B ≤ C := by unfold C; linarith [mul_nonneg hR.le hD]
  have h₂ : D ≤ C := by unfold C; linarith [mul_nonneg hR.le hD]
  have h₃ : R * D ≤ C := by unfold C; linarith
  refine ⟨C,hB.trans_le h₁,?_⟩
  intro ε τ n f hf hε he t ht x v
  have hε' := hf.amplitude
  have hw := gaussianWeight_pos p t x v
  have hs : Source p γ A 2 (D * ε ^ 2) 0 (commutedSource γ A n I f) :=
    hd hf hε he
  refine ⟨?_, ⟨commutedSource γ A n I f t x v, ?_, ?_⟩, ?_⟩
  · have hi := hb hf hε he t ht x v
    rw [zero_mul,add_zero] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hε'.le) hw.le)
  · simpa only [sub_add_cancel] using hf.derivative I t ht (x - t • v) v
  · have hi := hs t ht x v
    rw [zero_mul,add_zero] at hi
    have hrate := rate_nonneg p γ A t x v
    apply hi.trans
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sq_nonneg ε)) hw.le
    exact (mul_le_mul (rate_le_common _ _ _ _ _ _) hc (by positivity)
      (hrate.trans (rate_le_common _ _ _ _ _ _))).trans_eq (by ring)

  · have hi := hs.increment hf hr (by positivity) le_rfl ht (x - t • v) v
    have hl := word_free_transport (model_smooth p ε τ) (model_line p ε τ) I t (x - t • v) v
    rw [sub_add_cancel] at hl
    rw [zero_mul,add_zero, word_congr he I, ← hl, ← on_line p t, sub_add_cancel] at hi
    rw [word_sub (hf.smooth.smooth t ht) (model_smooth p ε τ t) I]
    refine hi.trans ?_
    exact (show _ = R * D * ε ^ 2 * gaussianWeight p t x v by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg ε)) hw.le)

/-- Proposition 3 under angular cutoff, with W replaced by the Gaussian.
Every positive regularisation has a solution and all such solutions
obey the same bounds. The common weight also satisfies Lemma 2. -/
theorem regularized (hp : Parameters p γ s false) (A : AngularLaw s false) :
    CharacteristicBounds p γ A (common p γ A) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → ∀ τ, ∀ n : ℕ, 0 < n →
        ∃ f, Regularized p (radialApprox γ n) (A.μn n) (model p ε τ 0) 2 f) ∧
      (∀ I, ∃ C : ℝ, 0 < C ∧ ∀ {ε τ : ℝ} {n : ℕ} {f : Gas},
        0 < ε → ε ≤ ε₀ → 0 < n →
        Regularized p (radialApprox γ n) (A.μn n) (model p ε τ 0) 2 f →
        Bounds p ε τ C I f (common p γ A)) := by
  obtain ⟨U,hU⟩ := model_weightedData hp.p_gt
  obtain ⟨δ,hδ,hu⟩ := Cutoff.uniform hp A U
  obtain ⟨η,hη,hg⟩ := uniform hp A U
  refine ⟨common_bounds hp A, min δ η, lt_min hδ hη, ?_, ?_⟩
  · intro ε hε hs τ n hn
    exact hu.regularized hp hε (hs.trans (min_le_left _ _)) (hU ε hε τ) hn
  · intro I
    obtain ⟨C,hC,hc⟩ := bounds hp hg I
    refine ⟨C,hC,?_⟩
    intro ε τ n f hε hs hn hf
    have hd := hf.development hp hn hε (by norm_num) (hU ε hε τ)
    exact hc hd (hs.trans (min_le_right _ _)) (funext fun x => funext (hf.initial x))

end Boltzmann.Geometry.Gaussian
