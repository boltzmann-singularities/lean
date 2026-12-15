module

public import BoltzmannBlowup.Fluid.LerayFlight.Costs

/-!
# Localisation of the acoustic observations

Each square observation is controlled by the acoustic energy on
the support of the test. Summing this energy on disjoint shells uses
only the global bound from Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Energy LerayAveraging

variable {C B a b c L M t : ℝ} {g : ℝ → ℝ}
  {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field}

/-- The sum of the square integrals of pressure and velocity on a set. -/
def localEnergy (P : Scalar) (V : Field) (t : ℝ) (S : Set Vel) :=
  (∫ x in S, P t x ^ 2) + ∑ i, ∫ x in S, V t x i ^ 2

private theorem local_cauchy {f φ : Potential} {S : Set Vel}
    (hB : 0 < B) (hf : SquareBound volume f C) (hφ : SquareBound volume φ B)
    (hz : ∀ x ∉ S, φ x = 0) :
    (∫ x, f x * φ x)^2 ≤ B * ∫ x in S, f x ^ 2 := by
  have hi := SquareBound.of_int hf.meas (hf.int.integrableOn (s := S)).integrable
  have he : (∫ x in S, φ x * f x) = ∫ x, f x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [← he]
  exact cauchy hB (reduce hφ Measure.restrict_le_self) hi

private theorem four_sq (r : ℝ) (w : Fin 3 → ℝ) :
    (r + ∑ i, w i)^2 ≤ 4 * (r^2 + ∑ i, w i ^ 2) := by
  simp only [Fin.sum_univ_three]
  nlinarith only [sq_nonneg (r-w 0),sq_nonneg (r-w 1),sq_nonneg (r-w 2),
    sq_nonneg (w 0-w 1),sq_nonneg (w 0-w 2),sq_nonneg (w 1-w 2)]

/-- Energy of an observation against a test supported on a set S. -/
theorem pairing_local {P : Scalar} {V : Field} {S : Set Vel} {φ : Potential} {W : Probe}
    (hp : SquareBound volume (P t) C)
    (hu : ∀ i, SquareBound volume (fun x => V t x i) C)
    (hB : 0 < B) (hφ : SquareBound volume φ B) (hw : ∀ i, SquareBound volume (W i) B)
    (hz : ∀ x ∉ S, φ x = 0) (hz' : ∀ i, ∀ x ∉ S, W i x = 0) :
    pairing P V t φ W ^ 2 ≤ 4 * B * localEnergy P V t S := by
  refine (four_sq _ (fun i => ∫ x, V t x i * W i x)).trans ?_
  rw [mul_assoc,localEnergy,mul_add B,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (local_cauchy hB hp hφ hz) (Finset.sum_le_sum fun i _ =>
      local_cauchy hB (hu i) (hw i) (hz' i))) (by norm_num)

/-- The energy of one radial observation uses only the annulus of the profile. -/
theorem observe_local {P : Scalar} {V : Field}
    (hp : SquareBound volume (P t) C) (hu : ∀ i, SquareBound volume (fun x => V t x i) C)
    (hg : Annular a b g) (hm : Size g M) (hc : 0 < c)
    (hca : c ≤ a) (hL : b-a ≤ L) (k : ℝ) (y : Vel) :
    observe k y P V g t ^ 2 ≤
      4 * (waveCost c L k * M^2) * localEnergy P V t (band y a b) := by
  have hl := (sub_nonneg.mpr hg.order).trans hL
  exact pairing_local hp hu (mul_pos (waveCost_pos hl _ _) (pow_pos hm.pos 2))
    (hg.scalar_bound hm hc hL k y) (hg.vector_bound hm hc hca hL k y)
    (hg.scalar_zero k y) (hg.vector_zero y)

/-- Bound from the full energy on an arbitrary spatial set. -/
theorem localEnergy_le {P : Scalar} {V : Field} (hp : SquareBound volume (P t) C)
    (hu : ∀ i, SquareBound volume (fun x => V t x i) C) (S : Set Vel) :
    localEnergy P V t S ≤ 4 * C := by
  refine (add_le_add (reduce hp (Measure.restrict_le_self (s := S))).le
    (Finset.sum_le_sum fun i _ => (reduce (hu i) (Measure.restrict_le_self (s := S))).le))
    |>.trans_eq ?_
  simp only [Fin.sum_univ_three]
  ring

/-- Summation on spatially disjoint sets does not increase the full energy. -/
theorem localEnergy_sum {P : Scalar} {V : Field} (hp : SquareBound volume (P t) C)
    (hu : ∀ i, SquareBound volume (fun x => V t x i) C) {S : ℕ → Set Vel}
    (hm : ∀ j, MeasurableSet (S j)) (hd : Pairwise (Function.onFun Disjoint S)) (N : ℕ) :
    (∑ j ∈ Finset.range N, localEnergy P V t (S j)) ≤ 4 * C := by
  have he (f : Potential) (hf : SquareBound volume f C) :
      (∑ j ∈ Finset.range N, ∫ x in S j, f x ^ 2) =
        ∫ x in ⋃ j ∈ Finset.range N, S j, f x ^ 2 :=
    (integral_biUnion_finset _ (fun j _ => hm j) (fun _ _ _ _ hij => hd hij)
      (fun _ _ => hf.int.integrableOn)).symm
  unfold localEnergy
  rw [Finset.sum_add_distrib,he _ hp,Finset.sum_comm]
  have h₁ (i : Fin 3) := he _ (hu i)
  simp only [h₁]
  exact localEnergy_le hp hu _

/-- Uniform bound linear in the amplitude of the radial profile. -/
theorem Acoustic.amplitude (h : Acoustic e p u) (hc : 0 < c) (hl : 0 ≤ L)
    (k : ℝ) (y : Vel) :
    ∃ D > (0:ℝ), ∀ {a b M : ℝ} {g : ℝ → ℝ}, Annular a b g → Size g M →
      c ≤ a → b-a ≤ L → ∀ n t, 0 ≤ t → |observe k y (p n) (u n) g t| ≤ D * M := by
  obtain ⟨C,hC,he⟩ := h.energy
  have hw := waveCost_pos hl c k
  refine ⟨Real.sqrt (16*waveCost c L k*C),by positivity,
    fun {a b M g} hg hm ha hb n t ht => ?_⟩
  obtain ⟨hp,hu⟩ := he n t ht
  have h₁ := observe_local hp hu hg hm hc ha hb k y
  have h₂ := mul_le_mul_of_nonneg_left (localEnergy_le hp hu (band y a b))
    (by positivity : 0 ≤ 4 * (waveCost c L k * M^2))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hm.pos.le)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  exact (h₁.trans h₂).trans_eq (by ring)


end BoltzmannBlowup.Fluid.LerayFlight
