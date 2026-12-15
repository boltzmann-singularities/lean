module

public import BoltzmannBlowup.Phase.DifferenceFatou

/-!
# Summing the directional estimates

For the Sobolev assertion of Theorem 1 (`theo:main`, §2.5), Plancherel
gives the unweighted part of the phase energy. An orthonormal basis
and a finite sum of directional energies control the rest. The constant
in `euclidean_bound` is independent of the function being estimated,
as needed when taking differences between two times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup.PhaseDifference

private theorem sum_pow_bound {ι : Type*} (j : ℕ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (S : Finset ι) :
    (1 + ∑ i ∈ S, v i) ^ j ≤
      ((2 : ℝ) ^ (j - 1)) ^ S.card * (1 + ∑ i ∈ S, (v i) ^ j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      add_left_comm 1 (v a), add_left_comm 1 (v a ^ j), pow_succ', mul_assoc]
    refine (add_pow_le (hv a) (add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ => hv i)) j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (pow_nonneg (hv a) _)
      (one_le_pow₀ (one_le_pow₀ (by norm_num)))) ih

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem weight_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (F : E → ℂ) (j : ℕ) (s : ℝ) (hsj : s ≤ j) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2 ≤
      ((2 : ℝ) ^ (j - 1)) ^ Fintype.card ι *
        (‖𝓕 F ξ‖ ^ 2 + ∑ i, direction F j (b i) ξ) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖ξ‖) :
    (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) hsj
  rw [Real.rpow_natCast] at h₁
  have h₂ := sum_pow_bound j (fun i => ‖⟪b i, ξ⟫‖ ^ 2) (fun _ => sq_nonneg _) Finset.univ
  rw [b.sum_sq_norm_inner_right, Finset.card_univ] at h₂
  refine (mul_le_mul_of_nonneg_right (h₁.trans h₂) (sq_nonneg _)).trans_eq ?_
  simp only [direction, mul_assoc, add_mul, Finset.sum_mul, one_mul, ← pow_mul]

/-- Inhomogeneous phase Sobolev energy from L² estimates on repeated
forward differences in unit directions. The constant depends only on
the dimension and the integer order of differences. -/
theorem euclidean_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (j : ℕ) (s : ℝ) (hsj : s ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : E → ℂ) (K : ℝ), Integrable F →
      Integrable (fun x => ‖F x‖ ^ 2) → 0 ≤ K →
      (∀ e : E, ‖e‖ ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
        (∫ x, ‖increment F (h • e) j x‖ ^ 2) ≤ K * h ^ (2*j)) →
      Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2) ∧
      (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2) ≤ C * (K + ∫ x, ‖F x‖ ^ 2) := by
  let ι := Fin (Module.finrank ℝ E)
  let b : OrthonormalBasis ι ℝ E := stdOrthonormalBasis ℝ E
  let N : ℝ := Fintype.card ι
  let D : ℝ := ((2 : ℝ) ^ (j - 1)) ^ Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D * (1+N), by positivity, ?_⟩
  intro F K hi h₂ hK hb
  obtain ⟨hP, he⟩ := slice_plancherel hi h₂
  have hdir (i : ι) := direction_bound hi h₂ j (b i) hK (hb _ (b.norm_eq_one i).le)
  have hS := integrable_finsetSum (f := fun i => direction F j (b i))
    Finset.univ fun i _ => (hdir i).1
  have hsum : (∫ ξ, ∑ i, direction F j (b i) ξ) ≤ N * K := by
    rw [integral_finsetSum _ (fun i _ => (hdir i).1)]
    refine (Finset.sum_le_sum (fun i _ => (hdir i).2)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : Measurable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2) := by
    have hc := slice_fourier_continuous hi
    fun_prop
  have hmaj := (hP.add hS).const_mul D
  have hI := hmaj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact weight_bound b F j s hsj ξ)
  refine ⟨hI, (integral_mono hI hmaj (weight_bound b F j s hsj)).trans ?_⟩
  rw [integral_const_mul, integral_add' hP hS, he, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  have h0 : 0 ≤ ∫ x, ‖F x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [hsum, hK, mul_nonneg hN h0]

end BoltzmannBlowup.PhaseDifference
