module

public import Boltzmann.Angular.WordEnergy

/-!
# Closing the barrier estimate for a finite family of words

Section 4, last paragraph of `prop:uniform`. The product estimate is
required only under comparison on the current time slice. The fixed
regularisation bound supplies the uniform rate needed to extend the
comparison, with no change to the amplitude threshold.

Proposition 3 (`prop:uniform`). See `Development.compare_words`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Geometry

variable {ι : Type*} [Fintype ι] {p γ s ε T M C D : ℝ} {A : AngularLaw s true}
  {U : WordConstants} {n : ℕ} {f : Gas}

/-- From the product estimate `eq:bootstrap` for a vector of words,
obtain a bound on every component on the entire interval. -/
theorem Development.compare_words (hf : Development p γ s A U ε n T f)
    (I : ι → List TransportField) (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsmall : comparisonStrength C (eta p γ s) * ε ≤ 1)
    (hinit : 2 * (∑ i, |U (I i)|) ≤ M)
    (hboot : ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 →
       let B := barrier p (eta p γ s) M (comparisonStrength C (eta p γ s)) ε t
       (∀ x v, ‖pack (fun i => word (I i) f t x) v‖ ≤ B x v) → ∀ x v,
       (∑ i, 2 * word (I i) f t x v * commutedSource γ A n (I i) f t x v) ≤
         C * ε * E (eta p γ s) t x v * B x v ^ 2 +
          D * (B x v ^ 2 - ‖pack (fun i => word (I i) f t x) v‖ ^ 2)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i, SliceBound p t (M * Real.exp 9 * ε) (word (I i) f) := by
  let η := eta p γ s
  let K := comparisonStrength C η
  let B := barrier p η M K ε
  have hη := hf.params.eta_lt_one
  have hε := hf.amplitude
  have hK : 0 < K := comparisonStrength_pos hC hη
  have hB (t : ℝ) (x v : Vel) : 0 < B t x v := barrier_pos hM hε _ _ _ _ _ _
  obtain ⟨R, hR, hr⟩ := hf.energy_bound I
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (_ht' : t ≠ 1) (y v : Vel) :
      DifferentiableAt ℝ (fun a => wordEnergy I f a (y + a • v) v) t ∧
      alongDerivative (wordEnergy I f) t y v ≤ R / (M * ε) ^ 2 * B t (y + t • v) v ^ 2 := by
    refine ⟨(hf.energy_deriv I ht y v).differentiableAt, (hr t ht y v).trans ?_⟩
    have ht₂ : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1.le, ht.2.le.trans hf.endpoint.2⟩
    have h := (barrier_bounds hη hM.le hε.le hK.le hsmall ht₂ p (y + t • v) v).1
    have hs := pow_le_pow_left₀ (mul_nonneg (mul_pos hM hε).le
      (W_pos p t (y + t • v) v).le) h 2
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
    exact le_of_eq (by field_simp)
  have hprod (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (ht' : t ≠ 1)
      (he : ∀ x v, wordEnergy I f t x v ≤ B t x v ^ 2) (y v : Vel) :
      alongDerivative (wordEnergy I f) t y v ≤
        C * ε * E η t (y + t • v) v * B t (y + t • v) v ^ 2 +
        D * (B t (y + t • v) v ^ 2 - wordEnergy I f t (y + t • v) v) := by
    rw [alongDerivative, (hf.energy_deriv I ht y v).deriv]
    exact hboot t ht ht' (fun x w => le_of_sq_le_sq (he x w) (hB t x w).le) (y + t • v) v
  obtain ⟨L, hL, hl⟩ := barrier_bootstrap hf.params.eta_nonneg hη hC (by positivity)
    hD hM hε hsmall hf.endpoint.2 (wordEnergy I f) (hf.continuous_energy I)
    (fun _ _ => wordEnergy_nonneg I f _) (hf.initial_energy I hinit) hd hprod
  intro t ht i x v
  have he : wordEnergy I f t x v ≤ B t x v ^ 2 :=
    (hl t ht x v).trans (mul_le_of_le_one_left (sq_nonneg _) hL.le)
  have ht₂ : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans hf.endpoint.2⟩
  exact ((abs_le_pack (fun i => word (I i) f t x) v i).trans
    (le_of_sq_le_sq he (hB t x v).le)).trans
      (barrier_bounds hη hM.le hε.le hK.le hsmall ht₂ p x v).2

end Boltzmann
