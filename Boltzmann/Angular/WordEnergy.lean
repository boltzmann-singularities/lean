module

public import Boltzmann.Construction.Dissipation
public import Boltzmann.Construction.Orders

/-!
# Squared length of a vector of commuted solutions

Section 4, `eq:bootstrap`. The finite vector may include the empty
word. The fixed-n bound on its derivative is uniform over the
characteristics, though it can depend on all of the word indices.

Equation (4.9) (`eq:bootstrap`). See `Development.energy_deriv` and
`Development.energy_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Geometry

variable {ι : Type*} [Fintype ι] {p γ s ε T t M : ℝ} {A : AngularLaw s true}
  {U : WordConstants} {n : ℕ} {f : Gas}

/-- The squared norm of the family of transported words. -/
def wordEnergy (I : ι → List TransportField) (f : Gas) : Gas := fun t x v =>
  ‖pack (fun i => word (I i) f t x) v‖ ^ 2

/-- Sum of squares representation. -/
theorem wordEnergy_eq (I : ι → List TransportField) (f : Gas) (t : ℝ) (x v : Vel) :
    wordEnergy I f t x v = ∑ i, word (I i) f t x v ^ 2 := by
  simp only [wordEnergy, EuclideanSpace.norm_sq_eq, pack_apply, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of the squared length. -/
theorem wordEnergy_nonneg (I : ι → List TransportField) (f : Gas) (t : ℝ) (x v : Vel) :
    0 ≤ wordEnergy I f t x v := sq_nonneg _

/-- Initial comparison from the individual initial bounds. -/
theorem Development.initial_energy (hf : Development p γ s A U ε n T f)
    (I : ι → List TransportField) (hinit : 2 * (∑ i, |U (I i)|) ≤ M) (x v : Vel) :
    wordEnergy I f 0 x v ≤ (M * ε * W p 0 x v / 2) ^ 2 := by
  have hW := W_pos p 0 x v
  have hε := hf.amplitude
  rw [wordEnergy_eq]
  have h (i : ι) : |word (I i) f 0 x v| ≤ |U (I i)| * ε * W p 0 x v :=
    (hf.initial (I i) x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le) hW.le)
  have hs : (∑ i, |word (I i) f 0 x v|) ≤ M * ε * W p 0 x v / 2 := by
    apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinit hε.le) hW.le]
  have hn : ∀ i ∈ Finset.univ, 0 ≤ |word (I i) f 0 x v| := fun _ _ => abs_nonneg _
  simpa only [sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg hn).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg hn) hs 2)

/-- Continuity of the squared length on the full interval of existence. -/
theorem Development.continuous_energy (hf : Development p γ s A U ε n T f)
    (I : ι → List TransportField) (y v : Vel) :
    ContinuousOn (fun t => wordEnergy I f t (y + t • v) v) (Icc 0 T) := by
  simp_rw [wordEnergy_eq]
  exact continuousOn_finsetSum _ fun i _ => ((hf.smooth.words (I i)).line y v).pow 2

/-- Exact evolution of the squared length on each open characteristic. -/
theorem Development.energy_deriv (hf : Development p γ s A U ε n T f)
    (I : ι → List TransportField) (ht : t ∈ Ioo (0 : ℝ) T) (y v : Vel) :
    HasDerivAt (fun r => wordEnergy I f r (y + r • v) v)
      (∑ i, 2 * word (I i) f t (y + t • v) v *
        commutedSource γ A n (I i) f t (y + t • v) v) t := by
  simp_rw [wordEnergy_eq]
  apply HasDerivAt.fun_sum
  intro i _
  simpa using (hf.hasDerivAt (I i) ht y v).fun_pow 2

/-- Before using any uniform estimate, the fixed regularisation controls
the derivative by a multiple of W². -/
theorem Development.energy_bound (hf : Development p γ s A U ε n T f)
    (I : ι → List TransportField) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioo (0 : ℝ) T, ∀ y v,
      alongDerivative (wordEnergy I f) t y v ≤ D * W p t (y + t • v) v ^ 2 := by
  choose B hB hb using fun i => (hf.smooth.words (I i)).bound
  choose R hR hr using fun i => (hf.source (I i)).bound
  refine ⟨∑ i, 2 * B i * R i, Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by norm_num) (hB i)) (hR i), ?_⟩
  intro t ht y v
  unfold alongDerivative
  rw [(hf.energy_deriv I ht y v).deriv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let x := y + t • v
  have hW := W_pos p t x v
  have ht' := Ioo_subset_Icc_self ht
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hb i t ht' x v) (by norm_num))
    (hr i t ht' x v) (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (hB i) hW.le))).trans
  unfold x
  exact le_of_eq (by ring)

end Boltzmann
