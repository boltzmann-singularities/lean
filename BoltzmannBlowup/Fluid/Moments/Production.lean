module

public import BoltzmannBlowup.Fluid.Moments.Testing

/-!
# Local entropy production

The symmetry of the two collision directions gives the factor one quarter
in the entropy identity of `th:main` (i). In `sec:perturbation` this
calculation is performed at a single position. The global argument needs
only integrability of the signed source and nonnegativity of production.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open Energy

variable {f : Vel → ℝ} {A K : ℝ}

/-- A positive input gives a positive product for every pair. -/
theorem product_pos (hf : ∀ v, 0 < f v) (z : Vel × Vel) : 0 < product f z :=
  mul_pos (hf _) (hf _)

/-- Local production in terms of incoming and outgoing products. -/
theorem production_eq (f : Vel → ℝ) (p : Vel × CollisionSpace) :
    production f p = (product f (afterPair p) - product f (beforePair p)) *
      Real.log (product f (afterPair p) / product f (beforePair p)) / 4 := rfl

/-- Nonnegativity of the production density. -/
theorem production_nonneg (hf : ∀ v, 0 < f v) (p : Vel × CollisionSpace) :
    0 ≤ production f p := by
  rw [production_eq]
  have ha := product_pos hf (afterPair p)
  have hb := product_pos hf (beforePair p)
  refine div_nonneg ?_ (by norm_num)
  rcases le_total (product f (beforePair p)) (product f (afterPair p)) with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((one_le_div hb).mpr h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr h))

/-- The two logarithms add to the logarithm of the product ratio. -/
theorem pairLog_eq (hf : ∀ v, 0 < f v) (z : Vel × Vel) :
    pairLog f z = Real.log (product f z) - Real.log (product M z) := by
  simp only [pairLog, logRatio, product,
    Real.log_mul (hf _).ne' (hf _).ne', Real.log_mul (M_pos _).ne' (M_pos _).ne',
    Real.log_div (hf _).ne' (M_pos _).ne']
  ring

/-- The collision invariant cancels in the paired logarithms. -/
theorem production_test (hf : ∀ v, 0 < f v) (p : Vel × CollisionSpace) :
    production f p = (-1/4 : ℝ) * (pairTest f (beforePair p, afterPair p) +
      pairTest f (afterPair p, beforePair p)) := by
  have he : product M (afterPair p) = product M (beforePair p) := maxwell_pair p.1 p.2
  rw [production_eq, Real.log_div (product_pos hf _).ne' (product_pos hf _).ne']
  simp only [pairTest, pairLog_eq hf, he]
  ring

/-- At every position with two finite moments the production is
integrable and exactly equals minus the tested signed source. -/
theorem local_identity (hf : VBound 2 f A) (hp : ∀ v, 0 < f v) (hk : 0 ≤ K)
    (hl : ∀ v, |logRatio v (f v)| ≤ K * bracket v ^ (2 : ℝ)) :
    Integrable (production f) collisionVolume ∧
    (∫ p, production f p ∂collisionVolume) = -(∫ v, entropyRate f v) := by
  obtain ⟨hi,he⟩ := pairTest_integral hf (tested_integrable hf hk hl)
  have hm : Measurable (pairTest f) := by
    have hm := hf.measurable
    have hc := continuous_M.measurable
    unfold pairTest product pairLog logRatio
    fun_prop
  obtain ⟨hi',he'⟩ := pair_exchange hm hi
  have hu : production f = fun p => (-1/4 : ℝ) *
      (pairTest f (beforePair p, afterPair p) + pairTest f (afterPair p, beforePair p)) :=
    funext (production_test hp)
  rw [hu]
  refine ⟨(hi.add hi').const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi hi', he', he]
  ring

/-- Measurability of production in position, velocities and angle. -/
theorem production_meas {g : Vel → Vel → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : Vel × Vel × CollisionSpace => production (g z.1) z.2) := by
  have hm (p : (Vel × Vel × CollisionSpace) → Vel × Vel) (hp : Measurable p) :
      Measurable (fun z => product (g z.1) (p z)) :=
    (hg.comp (measurable_fst.prodMk hp.fst)).mul (hg.comp (measurable_fst.prodMk hp.snd))
  have ha := hm _ (after_preserving.measurable.comp measurable_snd)
  have hb := hm _ (before_preserving.measurable.comp measurable_snd)
  exact ((ha.sub hb).mul (ha.div hb).log).div_const _

end BoltzmannBlowup.Fluid.Moments
