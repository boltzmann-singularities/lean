module

public import BoltzmannBlowup.Fluid.Spectral.CollisionMode
public import BoltzmannBlowup.Fluid.Moments.Exchange

/-!
# Pair cancellations in the renormalised source

For the conservation limits of Remark 4 after `sec:conclude`,
`pair_cancel` applies particle exchange and incoming-outgoing reversal
to the square-root collision rate. Both `rate_base` and `rate_P`
follow since the test laws and the Maxwellian are preserved.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy (Pair rate)
open Energy (afterPair beforePair collisionVolume before_preserving after_preserving
  swap_preserving swapPair after_swap preserved_integral)

variable {W : Vel → ℝ} {F : Gas} {t ε : ℝ} {x : Vel}

/-- Paired moments of the antisymmetric square-root rate vanish whenever
symmetrising the test gives a conserved quantity. -/
theorem pair_cancel (hm : Measurable (F t x)) (hr : MemLp (rate ε F t x) 2 collisionVolume)
    {K : Vel × Vel → ℝ} (mk : Measurable K) (hk : MemLp (K ∘ beforePair) 2 collisionVolume)
    (he : ∀ p : Pair, K (afterPair p) + K (afterPair p).swap =
      K (beforePair p) + K (beforePair p).swap) :
    (∫ p, rate ε F t x p * K (beforePair p) ∂collisionVolume) = 0 := by
  let A (q : Vel × Vel) := Real.sqrt (F t x q.1 * F t x q.2)
  have ma : Measurable A := by unfold A; fun_prop
  let B (p : Pair) := rate ε F t x p * K (beforePair p)
  have eq (p : Pair) : rate ε F t x p = (A (afterPair p) - A (beforePair p)) / ε ^ 2 := rfl
  have mb : Measurable B := by
    unfold B
    simp only [eq]
    have h₁ := after_preserving.measurable
    have h₂ := before_preserving.measurable
    fun_prop
  have ib : Integrable B collisionVolume := hr.integrable_mul hk
  let G (q : (Vel × Vel) × (Vel × Vel)) :=
    (A q.2 - A q.1) / ε ^ 2 * (K q.1 + K q.1.swap)
  have mg : Measurable G := by unfold G; fun_prop
  have eb (p : Pair) : G (beforePair p,afterPair p) = B p + (B ∘ swapPair) p := by
    simp only [G,B,eq,Function.comp_apply,after_swap,mul_add]
    simp only [A,beforePair,swapPair,Prod.swap,mul_comm (F t x p.2.1)]
  have ig : Integrable (fun p => G (beforePair p,afterPair p)) collisionVolume := by
    simp_rw [eb]
    exact ib.add (swap_preserving.integrable_comp_of_integrable ib)
  have eg (p : Pair) : G (afterPair p,beforePair p) = -G (beforePair p,afterPair p) := by
    simp only [G,he p]
    ring
  have hh := (Moments.pair_exchange mg ig).2
  simp_rw [eg,integral_neg,eb] at hh
  rw [integral_add ib (swap_preserving.integrable_comp_of_integrable ib),
    Function.comp_def,preserved_integral swap_preserving mb] at hh
  change (∫ p, B p ∂collisionVolume) = 0
  linarith

/-- Cancellation against a single weighted collision mode. -/
theorem rate_base (hW : CollisionMode W) (hm : Measurable (F t x))
    (hr : MemLp (rate ε F t x) 2 collisionVolume) :
    (∫ p, rate ε F t x p * (W p.1 * sqrtM p.1 * sqrtM p.2.1) ∂collisionVolume) = 0 := by
  let K (q : Vel × Vel) := W q.1 * sqrtM q.1 * sqrtM q.2
  have mk : Measurable K := by
    have := hW.growth.1.continuous
    have := continuous_sqrtM
    unfold K
    fun_prop
  refine pair_cancel hm hr mk hW.base_memLp fun p => ?_
  have he (q : Vel × Vel) : K q + K q.swap =
      (W q.1 + W q.2) * (sqrtM q.1 * sqrtM q.2) := by
    unfold K
    simp only [Prod.swap]
    ring
  rw [he,he,hW.law,show sqrtM (afterPair p).1 * sqrtM (afterPair p).2 =
    sqrtM p.1 * sqrtM p.2.1 from Regular.sqrtM_pair _ _]
  rfl

/-- Cancellation with the extra conserved sum of projected relative fluctuations. -/
theorem rate_P (hW : CollisionMode W) (hm : Measurable (F t x))
    (hr : MemLp (rate ε F t x) 2 collisionVolume) (H : Vel → ℝ) :
    (∫ p, rate ε F t x p * (W p.1 * (P H p.1 * sqrtM p.2.1 + sqrtM p.1 * P H p.2.1))
      ∂collisionVolume) = 0 := by
  let K (q : Vel × Vel) := W q.1 * sum (P H) q
  have mk : Measurable K := by
    have hv := hW.growth.1.continuous
    have hh := P_continuous H
    have hs := continuous_sqrtM
    unfold K sum
    fun_prop
  refine pair_cancel hm hr mk (hW.P_memLp H) fun p => ?_
  have he (q : Vel × Vel) : K q + K q.swap =
      (W q.1 + W q.2) * sum (P H) q := by
    simp only [K,sum,Prod.swap]
    ring
  have hs := sub_eq_zero.mp (jump_P H p)
  rw [he,he,hW.law,hs]
  rfl

/-- Equivalent zeroth order formula with the Maxwellian in the velocity mode. -/
theorem rate_cancel (hW : CollisionMode W) (hm : Measurable (F t x))
    (hr : MemLp (rate ε F t x) 2 collisionVolume) :
    (∫ p, rate ε F t x p * (sqrtM p.1 * W p.1) * sqrtM p.2.1 ∂collisionVolume) = 0 := by
  simpa only [mul_comm (W _) (sqrtM _),mul_assoc] using rate_base hW hm hr

/-- Equivalent first order formula in terms of the relative polynomial. -/
theorem rate_cancel_P (hW : CollisionMode W) (hm : Measurable (F t x))
    (hr : MemLp (rate ε F t x) 2 collisionVolume) (H : Vel → ℝ) :
    (∫ p, rate ε F t x p * (sqrtM p.1 * W p.1) * sqrtM p.2.1 *
      (relative (P H) p.1 + relative (P H) p.2.1) ∂collisionVolume) = 0 := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (rate_P hW hm hr H)
  dsimp only [relative]
  have h₁ := (sqrtM_pos p.1).ne'
  have h₂ := (sqrtM_pos p.2.1).ne'
  field_simp

end BoltzmannBlowup.Fluid.Spectral
