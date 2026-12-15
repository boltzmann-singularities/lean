module

public import BoltzmannBlowup.Fluid.LerayEntropy.Gram

/-!
# Finite-dimensional projections without choosing independent components

In Remark 4 of `sec:conclude` the three diagonal stress modes are
linearly dependent. The normal equations suffice for the norm bound,
so the stress tensor can retain all nine entries throughout.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

section
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
  [Fintype ι] {r : X → ℝ} {f : ι → X → ℝ} {a b : ι → ℝ}

/-- The lower bound on the squared norm given by a solution of the normal equations.
The measured moments are `a`, and `b` are the coefficients of their projection. -/
theorem projection_lower (hr : MemLp r 2 μ) (hf : ∀ i, MemLp (f i) 2 μ)
    (ha : ∀ i, (∫ x, r x * f i x ∂μ) = a i)
    (hb : ∀ i, (∑ j, b j * ∫ x, f i x * f j x ∂μ) = a i) :
    (∑ i, b i * a i) ≤ ∫ x, r x ^ 2 ∂μ := by
  let u (x : X) := ∑ i, b i * f i x
  have hu : MemLp u 2 μ :=
    memLp_finsetSum _ (f := fun i x => b i * f i x) fun i _ => (hf i).const_mul _
  have pair (g : X → ℝ) (hg : MemLp g 2 μ) :
      (∫ x, g x * u x ∂μ) = ∑ i, b i * ∫ x, g x * f i x ∂μ := by
    simp_rw [u, Finset.mul_sum, mul_left_comm (g _) (b _)]
    rw [integral_finsetSum _ (f := fun i x => b i * (g x * f i x))
      (fun i _ => (hg.integrable_mul (hf i)).const_mul _)]
    simp_rw [integral_const_mul]
  have hr₁ : (∫ x, r x * u x ∂μ) = ∑ i, b i * a i := by
    rw [pair r hr]
    simp_rw [ha]
  have hu₁ : (∫ x, u x ^ 2 ∂μ) = ∑ i, b i * a i := by
    simp only [sq,pair u hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_comm (u _) (f i _),pair _ (hf i),hb i]
  have hi : Integrable (fun x => 2 * (r x * u x)) μ :=
    (hr.integrable_mul hu).const_mul _
  have h : (∫ x, 2 * (r x * u x) - u x ^ 2 ∂μ) ≤ ∫ x, r x ^ 2 ∂μ := by
    exact integral_mono (hi.sub hu.integrable_sq) hr.integrable_sq
      (fun x => by dsimp; nlinarith [sq_nonneg (r x - u x)])
  rw [integral_sub hi hu.integrable_sq,integral_const_mul,hr₁,hu₁] at h
  linarith

end

/-- The kinetic energy of a limit velocity costs at most twice the squared norm of
its square-root fluctuation. -/
theorem momentum_lower {f : Vel → ℝ} (hf : MemLp f 2 volume) :
    (1/2:ℝ) * (∑ i, momentum f i ^ 2) ≤ 2 * ∫ v, f v ^ 2 := by
  have h := projection_lower (a := momentum f) (b := fun i => 1/4 * momentum f i)
    hf momentum_mem
  have ha (i : Fin 3) : (∫ v, f v * (2 * sqrtM v * v i)) = momentum f i := by
    unfold momentum
    refine integral_congr_ae <| ae_of_all _ fun v => ?_
    ring
  specialize h ha (fun i => by simp [momentum_gram,delta,mul_ite]; ring)
  simp_rw [mul_assoc, ← sq, ← Finset.mul_sum] at h
  linarith

end BoltzmannBlowup.Fluid.LerayEntropy
