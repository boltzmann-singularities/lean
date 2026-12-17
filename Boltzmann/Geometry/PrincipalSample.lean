module

public import Boltzmann.Geometry.PrincipalFrequency
public import Boltzmann.Geometry.Offset
public import Boltzmann.Construction.Principal

/-!
# Integrating the vector pairing and the dissipation

Section 4, Proposition 3 (`eq:principal` (4.7)). The fixed sample representation
gives `paired_integral`, and `dissipative_integrable` justifies inserting
the nonnegative square. We use scalar sums in the integrals and the
Euclidean inner product in the pointwise comparison.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Principal
open MeasureTheory Geometry Fixed Set
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} {a : ℝ → ℝ}
  {p θ J C D : ℝ} {f : Vel → ℝ} {G : ι → Vel → ℝ} {v : Vel}

/-- The pairing of the vector at v with the regularised collision integrands. -/
def paired (a : ℝ → ℝ) (f : Vel → ℝ) (G : ι → Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  ∑ i, 2 * G i v * term a f (G i) v u

/-- The finite sum equals the Euclidean inner product, with no factor depending on ι. -/
theorem paired_eq (a : ℝ → ℝ) (f : Vel → ℝ) (G : ι → Vel → ℝ) (v : Vel) (u : Sample) :
    paired a f G v u =
      2 * ⟪pack G v, gainRate a f v u • pack G (v + offset u) -
        lossRate a f v u • pack G v⟫ := by
  rw [paired, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, pack_apply, Real.inner_apply, smul_eq_mul,
    term, gainRate, lossRate]
  ring


/-- The paired integrand is absolutely integrable. -/
theorem paired_integrable
    (hi : ∀ i, Integrable (term a f (G i) v) (sampleLaw μ)) :
    Integrable (paired a f G v) (sampleLaw μ) :=
  integrable_finsetSum Finset.univ (fun i _ => (hi i).const_mul (2 * G i v))

/-- The integral gives exactly twice the pairing of G with the vector of operators. -/
theorem paired_integral [IsFiniteMeasure μ] (hG : ∀ i, Continuous (G i))
    (hi : ∀ i, Integrable (term a f (G i) v) (sampleLaw μ)) :
    (∫ u, paired a f G v u ∂sampleLaw μ) =
      ∑ i, 2 * G i v * carleman a μ f (G i) v := by
  unfold paired
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (2 * G i v))]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_term (hG i) (hi i)]

/-- The dissipation density before integrating over the small-jump set. -/
def dissipative (a : ℝ → ℝ) (f : Vel → ℝ) (G : ι → Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  lossRate a f v u * ‖pack G (v + offset u) - pack G v‖ ^ 2

/-- At a fixed angular cutoff, boundedness suffices to justify integration
of the full dissipative square. -/
theorem dissipative_integrable (ha : Measurable a) (hf : Measurable f)
    (hG : ∀ i, Continuous (G i)) (hD : ∀ w, ‖pack G w‖ ≤ D)
    (hi : Integrable (gainRate a f v) (sampleLaw μ))
    (hc : ∀ u, 0 ≤ lossRate a f v u ∧ lossRate a f v u ≤ gainRate a f v u) :
    Integrable (dissipative a f G v) (sampleLaw μ) := by
  have hl : Integrable (lossRate a f v) (sampleLaw μ) := by
    have hm : Measurable (lossRate a f v) := by unfold lossRate; fun_prop
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (hc u).1]
    exact (hc u).2
  have hm : Measurable (fun u => ‖pack G (v + offset u) - pack G v‖ ^ 2) :=
    (((continuous_pack hG).measurable.comp
      (measurable_const.add measurable_offset)).sub measurable_const).norm.pow_const _
  refine hl.mul_bdd hm.aestronglyMeasurable (c := (D + D) ^ 2) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hD _) (hD _))) 2

end Boltzmann.Principal
