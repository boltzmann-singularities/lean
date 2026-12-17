module

public import Boltzmann.Geometry.GaussianRate
public import Boltzmann.Geometry.Estimates

/-!
# A common characteristic weight for both cutoff envelopes

Section 4, alternative cutoff comparison. Adding the Gaussian rate
preserves the bounds of Lemma 2 and gives a single characteristic
weight for both forms of Proposition 3.

Section 4 (`sec:construction`). See `Geometry.Gaussian.rate_le` and
`Geometry.Gaussian.common_bounds`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set
open scoped ENNReal

variable {p γ s : ℝ}

/-- A weight for both the Gaussian comparison and Lemma 2. -/
def common (p γ : ℝ) {s : ℝ} (A : AngularLaw s false) : Gas := fun t x v =>
  rate p γ A t x v + collisionWeight p γ s A t x v

/-- The combined weight dominates the Gaussian comparison rate. -/
theorem rate_le_common (p γ : ℝ) (A : AngularLaw s false) (t : ℝ) (x v : Vel) :
    rate p γ A t x v ≤ common p γ A t x v :=
  le_add_of_nonneg_right (zero_le_one.trans (one_le_collisionWeight _ _ _ _ _ _ _))

/-- Even after including the Gaussian contribution the rate grows at
most linearly in the velocity. -/
theorem rate_le (hp : Parameters p γ s false) (A : AngularLaw s false) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, rate p γ A t x v ≤ C * bracket v := by
  obtain ⟨B,hB,hb⟩ := large_cutoff hp A
  let D := gaussianAngleCoeff p γ 1 (ell p γ s) * (A.μ univ).toReal
  refine ⟨|D| + B, by positivity, fun t ht x v => ?_⟩
  have hv := bracket_pos v
  have hG := (gaussian_cutoff hp A t x v).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self D) hv.le))
  rw [rate, add_mul]
  exact add_le_add
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hG).trans_eq (ENNReal.toReal_ofReal (by positivity)))
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb t ht x v)).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

/-- All bounds in Lemma 2 hold with the common weight. -/
theorem common_bounds (hp : Parameters p γ s false) (A : AngularLaw s false) :
    CharacteristicBounds p γ A (common p γ A) := by
  obtain ⟨h₁,⟨B,hB,hb⟩,hv,⟨C,hC,hc⟩,hl⟩ := characteristicBounds_holds hp A
  obtain ⟨R,hR,hr⟩ := line_bound hp A
  have he (t : ℝ) (x v : Vel) : collisionWeight p γ s A t x v ≤ common p γ A t x v :=
    le_add_of_nonneg_left (rate_nonneg _ _ _ _ _ _)
  refine ⟨fun t x v => (h₁ t x v).trans (he t x v), ⟨R+B,by positivity,?_⟩, ?_,
    ⟨C,hC,fun t ht ht' x v => (hc t ht ht' x v).trans (mul_le_mul_of_nonneg_left
      (he t x v) hC.le)⟩, ?_⟩
  · intro y v
    have hi : IntegralBound (fun t => rate p γ A t (y + t • v) v) R
        (volume.restrict (Icc (0 : ℝ) 2)) := ⟨(hr y v).1, (hr y v).2⟩
    exact hi.add (hb y v)
  · intro hk
    obtain ⟨M,hM,hm⟩ := rate_le hp A
    obtain ⟨N,hN,hn⟩ := hv hk
    refine ⟨M+N,by positivity,fun t ht x v => ?_⟩
    rw [common,add_mul]
    exact add_le_add (hm t ht x v) (hn t ht x v)
  · intro δ hδ hδ'
    obtain ⟨K,hK,hk⟩ := hl δ hδ hδ'
    exact ⟨K,hK,fun t ht ht' x v => (hk t ht ht' x v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (he t x v) hK.le))⟩

end Boltzmann.Geometry.Gaussian
