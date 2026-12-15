module

public import BoltzmannBlowup.Fluid.LerayEntropy.Projection

/-!
# The sharp stress contribution to dissipation

The normal equations for the stress and heat jump modes diagonalise
by symmetry and trace cancellation. This gives the collision-space
lower bound underlying the Leray estimate of Remark 4, `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

/-- The limiting collision rate paired against a thermal flux jump. -/
def thermalFlux (r : Pair → ℝ) (i : Fin 3) :=
  ∫ p, r p * Spectral.jump (heatMode i) p ∂collisionVolume

/-- Symmetry of the stress tensor. -/
theorem flux_symm (r : Pair → ℝ) (i j : Fin 3) : flux r i j = flux r j i := by
  rw [flux,stress_symm]
  rfl

/-- The stress jump has vanishing trace. -/
theorem stress_jump_trace (p : Pair) : ∑ i, Spectral.jump (stressMode i i) p = 0 := by
  simp only [Spectral.jump,Spectral.sum,Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, stress_trace,zero_mul,mul_zero,add_zero,sub_zero]

/-- The stress tensor corresponding to any square-integrable rate has vanishing trace. -/
theorem flux_trace {r : Pair → ℝ} (hr : MemLp r 2 collisionVolume) :
    ∑ i, flux r i i = 0 := by
  unfold flux
  rw [← integral_finsetSum _ (f := fun i p => r p * Spectral.jump (stressMode i i) p)
    (fun i _ => hr.integrable_mul (Spectral.jump_memLp (stress_mem i i)))]
  simp_rw [← Finset.mul_sum,stress_jump_trace,mul_zero,integral_zero]

/-- Contracting the stress-jump Gram matrix against an arbitrary matrix. -/
theorem contract_covariance (b : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k, ∑ l, (1/4 * b k l) * (2 * covariance i j k l)) =
      1/2 * (b i j + b j i - 2/3 * delta i j * ∑ k, b k k) := by
  have h (k l : Fin 3) : 1/4 * b k l * (2 * covariance i j k l) =
      1/2 * (b k l * delta j l * delta i k + b k l * delta i l * delta j k -
        2/3 * delta i j * (b k l * delta k l)) := by
    unfold covariance
    ring
  simp_rw [h,← Finset.mul_sum, Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [delta,mul_ite,← Finset.mul_sum]

private theorem heat_stress_jump_gram (k i j : Fin 3) :
    (∫ p, Spectral.jump (heatMode k) p * Spectral.jump (stressMode i j) p
      ∂collisionVolume) = 0 := by
  simp_rw [mul_comm (Spectral.jump (heatMode k) _), stress_heat_jump_gram]

/-- Simultaneous sharp lower bound of the stress and heat contributions to the entropy
production, with the square roots of the Maxwellian included in both collision modes. -/
theorem transport_lower {r : Pair → ℝ} (hr : MemLp r 2 collisionVolume) :
    (1/4:ℝ) * (∑ i, ∑ j, flux r i j ^ 2) + 3/10 * (∑ i, thermalFlux r i ^ 2) ≤
      ∫ p, r p ^ 2 ∂collisionVolume := by
  let f : (Fin 3 × Fin 3) ⊕ Fin 3 → Pair → ℝ :=
    Sum.elim (fun z => Spectral.jump (stressMode z.1 z.2)) (fun i => Spectral.jump (heatMode i))
  let a : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ :=
    Sum.elim (fun z => flux r z.1 z.2) (thermalFlux r)
  let b : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ :=
    Sum.elim (fun z => 1/4 * flux r z.1 z.2) (fun i => 3/10 * thermalFlux r i)
  have hf (i) : MemLp (f i) 2 collisionVolume := by
    cases i with
    | inl z => exact Spectral.jump_memLp (stress_mem z.1 z.2)
    | inr i => exact Spectral.jump_memLp (heat_mem i)
  have ha (i) : (∫ p, r p * f i p ∂collisionVolume) = a i := by cases i <;> rfl
  have hb (i) : (∑ j, b j * ∫ p, f i p * f j p ∂collisionVolume) = a i := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    cases i with
    | inl z =>
      simp only [a,b,f,Sum.elim_inl,Sum.elim_inr,stress_jump_gram,stress_heat_jump_gram,
        mul_zero,Finset.sum_const_zero,add_zero,contract_covariance,flux_trace hr]
      rw [flux_symm r z.2 z.1]
      ring
    | inr i =>
      simp [a,b,f,heat_stress_jump_gram,heat_jump_gram,delta,mul_ite]
      ring
  have h := projection_lower hr hf ha hb
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  simpa only [a,b,Sum.elim_inl,Sum.elim_inr,mul_assoc,← sq,← Finset.mul_sum] using h

/-- Sharp stress lower bound used for the incompressible momentum equation. -/
theorem stress_lower {r : Pair → ℝ} (hr : MemLp r 2 collisionVolume) :
    (1/4:ℝ) * (∑ i, ∑ j, flux r i j ^ 2) ≤ ∫ p, r p ^ 2 ∂collisionVolume :=
  (le_add_of_nonneg_right (by positivity)).trans (transport_lower hr)

end BoltzmannBlowup.Fluid.LerayEntropy
