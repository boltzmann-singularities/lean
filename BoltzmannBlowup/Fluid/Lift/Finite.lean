module

public import BoltzmannBlowup.Fluid.Lift.Sum
public import BoltzmannBlowup.Fluid.Lift.TimeDensity

/-!
# Approximation of finite smooth time mixtures

For §3, `sec:inverse`, `eq:net`, the scalar approximation is applied to
the time profiles of a finite mixture of spatial spectra. The lemma
`finite_approximation` gives a single shell realisation and a uniform
error with the quadratic weight on the whole time axis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

variable {ι : Type}

/-- Finite sums lie in X and obey the triangle inequality there. -/
theorem finite_norm (S : Finset ι) (f : ι → Vel → Vel) (hf : ∀ i, MemX (f i)) :
    MemX (∑ i ∈ S, f i) ∧ xNorm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, xNorm (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, xNorm_zero, le_rfl, and_true] using memX_zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(hf i).add ih.1, (xNorm_add_le (hf i) ih.1).trans (add_le_add le_rfl ih.2)⟩

/-- Approximation of a single separated expression, before transforming in time. -/
theorem single_approximation (v : Spectrum) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Packet, ∀ s, (1+s^2) * xNorm (P.U s - a s • v.field) ≤ δ := by
  have hn := xNorm_nonneg v.field
  obtain ⟨φ, hφ⟩ := time_density a ha hc (δ / (xNorm v.field + 1)) (by positivity)
  refine ⟨separated φ v, fun s => ?_⟩
  rw [separated_U, ← sub_smul, xNorm_smul _ v.mem, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hφ s) hn).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- A finite sum of tensor products with arbitrary compact smooth time factors
can be approximated by a single admissible packet. -/
theorem finite_approximation (S : Finset ι) (v : ι → Spectrum) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hc : ∀ i, HasCompactSupport (a i))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Packet, ∀ s, (1+s^2) * xNorm (P.U s - ∑ i ∈ S, a i s • (v i).field) ≤ δ := by
  have he (i : ι) := single_approximation (v i) _ (ha i) (hc i)
    (δ / (S.card + 1 : ℝ)) (by positivity)
  choose p hp using he
  obtain ⟨P,hP⟩ := sum_packets p S
  refine ⟨P, fun s => ?_⟩
  rw [hP, ← Finset.sum_sub_distrib]
  have hm := finite_norm S (fun i => (p i).U s - a i s • (v i).field)
    (fun i => ((p i).U_mem s).sub ((v i).mem.smul _))
  refine (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => hp i s)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end BoltzmannBlowup.Fluid.Lift
