module

public import BoltzmannBlowup.Fluid.Lift.Integral
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Schwartz estimates for shell amplitudes

For §3, `sec:inverse` and `eq:liftdecay`, `tensor` constructs the products
of a spatial Schwartz function and a velocity cut-off. The chain rule
`norm_affine` tracks a linear perturbation of the phase variables before
taking derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convenient weighted bound with the Japanese bracket replaced by one plus the norm. -/
theorem rapid (f : 𝓢(E, ℝ)) (k n : ℕ) :
    ∃ C > (0:ℝ), ∀ x, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n))
    (k := k) (n := n) le_rfl le_rfl f
  refine ⟨max _ 1, ?_, fun x => (h x).trans (le_max_left _ _)⟩
  exact lt_max_of_lt_right zero_lt_one

/-- Integrability of all polynomially weighted time profiles. -/
theorem time_integrable (φ : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (fun t => ‖φ t‖ * (1 + ‖t‖) ^ n) := by
  have h := (φ.integrable.norm.add (φ.integrable_pow_mul volume n)).const_mul (2 ^ (n-1) : ℝ)
  apply h.mono' (by fun_prop)
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖φ t‖ * (2 ^ (n-1) * (1 ^ n + ‖t‖ ^ n)) :=
      mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (norm_nonneg t) n) (norm_nonneg _)
    _ = _ := by simp only [one_pow, Pi.add_apply]; ring

/-- Bound for a derivative of a Schwartz function pulled back by an affine map. -/
theorem norm_affine (f : 𝓢(F, ℝ)) (T : E →L[ℝ] F) (b : F) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u => f (b + T u)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (b + T x)‖ * ‖T‖ ^ n := by
  have hf : ContDiff ℝ ∞ (fun w => f (b + w)) := by fun_prop
  change ‖iteratedFDeriv ℝ n ((fun w => f (b + w)) ∘ T) x‖ ≤ _
  rw [T.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (b + T x)).norm_compContinuousLinearMap_le
      (fun _ : Fin n => T)

private theorem norm_contraction (f : 𝓢(F, ℝ)) (T : E →L[ℝ] F) (hT : ‖T‖ ≤ 1)
    (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ T) x‖ ≤ ‖iteratedFDeriv ℝ n f (T x)‖ := by
  have h := norm_affine f T 0 x n
  simp only [zero_add] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hT))

/-- Product of a Schwartz factor of each of the two phase variables. -/
def tensor (f g : 𝓢(Vel, ℝ)) : 𝓢(Phase, ℝ) where
  toFun p := f p.1 * g p.2
  smooth' := by fun_prop
  decay' k n := by
    let A := ContinuousLinearMap.fst ℝ Vel Vel
    let B := ContinuousLinearMap.snd ℝ Vel Vel
    choose C hC hf using fun i => rapid f k i
    choose D hD hg using fun i => rapid g k i
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * D (n-i), fun x => ?_⟩
    have h := norm_iteratedFDeriv_mul_le ((f.smooth ⊤).comp A.contDiff)
      ((g.smooth ⊤).comp B.contDiff) x (n := n) (by exact_mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg x) k)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ : ‖x‖ ≤ (1 + ‖A x‖) * (1 + ‖B x‖) := by
      change max ‖A x‖ ‖B x‖ ≤ _
      apply max_le <;> nlinarith [norm_nonneg (A x), norm_nonneg (B x)]
    have h₂ := norm_contraction f A (ContinuousLinearMap.norm_fst_le _ _ _) x i
    have h₃ := norm_contraction g B (ContinuousLinearMap.norm_snd_le _ _ _) x (n-i)
    calc
      _ ≤ ((1 + ‖A x‖) * (1 + ‖B x‖)) ^ k *
          ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f (A x)‖ * ‖iteratedFDeriv ℝ (n-i) g (B x)‖) := by
        gcongr
      _ = (n.choose i : ℝ) * ((1 + ‖A x‖)^k * ‖iteratedFDeriv ℝ i f (A x)‖) *
          ((1 + ‖B x‖)^k * ‖iteratedFDeriv ℝ (n-i) g (B x)‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (hf i (A x)) (by positivity)) (hg (n-i) (B x))
        (by positivity) (mul_nonneg (by positivity) (hC i).le)

/-- Evaluation of the separated amplitude. -/
@[simp] theorem tensor_apply (f g : 𝓢(Vel, ℝ)) (p : Phase) :
    tensor f g p = f p.1 * g p.2 := rfl

end BoltzmannBlowup.Fluid.Lift
