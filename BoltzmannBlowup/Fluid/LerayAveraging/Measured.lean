module

public import BoltzmannBlowup.Fluid.LerayAveraging.Harmonic

/-!
# Vanishing of smoothed profiles

For Remark 4 in `sec:conclude`, a translated annular gradient
produces a time measurement converging strongly to zero. Its product
with a bounded L² time test tends to zero as well. Combining this
with the slow tests and spatial harmonicity proves that even
time-dependent weakly null coefficients cannot detect a nonzero
smoothed limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight

/-- The acoustic estimate needed for a single kernel and all its centers. -/
structure Measured (U : ℝ) (u : ℕ → Field) (k : Potential) : Prop where
  /-- The spatial smoothing kernel. -/
  kernel : Korn.Kernel k
  /-- The gradient tests have vanishing time norm. -/
  gradients : ∀ y, (∀ n, Integrable (fun t => evaluate (u n) (gradient k y) t ^ 2) (times U)) ∧
    Tendsto (fun n => ∫ t, evaluate (u n) (gradient k y) t ^ 2 ∂times U) atTop (𝓝 0)

variable {U A : ℝ} {u : ℕ → Field} {v : Field} {G : Probe} {k : Potential}
  {e : ℕ → ℝ} {p : ℕ → Scalar} {g : ℕ → ℝ → ℝ} {σ : ℕ → ℕ}

private theorem pair_bound {a b : ℝ → ℝ} (hA : 0 < A)
    (ha : SquareBound (times U) a A)
    (hb : AEStronglyMeasurable b (times U))
    (hi : Integrable (fun t => b t ^ 2) (times U)) :
    |∫ t, a t * b t ∂times U| ≤ Real.sqrt (A * ∫ t, b t ^ 2 ∂times U) := by
  let b' := hb.mk b
  have he : b =ᵐ[times U] b' := hb.ae_eq_mk
  have hs : (fun t => b t ^ 2) =ᵐ[times U] (fun t => b' t ^ 2) :=
    he.mono fun _ h => congrArg (· ^ 2) h
  have hm : (fun t => a t * b t) =ᵐ[times U] (fun t => a t * b' t) :=
    he.mono fun _ h => congrArg (_ * ·) h
  rw [integral_congr_ae hm, integral_congr_ae hs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact cauchy hA ha (.of_int hb.measurable_mk (hi.congr hs))

/-- All the translated gradients annihilate any weak spatial limit of
the profiles. -/
theorem Measured.gradient_limit (hm : Measured U u k) (h : VelocityData U u v)
    (ha : Acoustic e p u) (hg : WeakNull U g) (hσ : Tendsto σ atTop atTop)
    (hl : ∀ i, Weak volume (fun j => timeTest U (g (σ j)) (u (σ j)) i) (G i))
    (y : Vel) : spatialPair G (gradient k y) = 0 := by
  obtain ⟨A,hA,hg'⟩ := hg.bounded
  have hw (i) : Good (gradient k y i) := (reflected_good hm.kernel y).coord i
  have he := evaluate_meas ha h.positive (fun i => (hw i).1.continuous.measurable)
  obtain ⟨hi,ht⟩ := hm.gradients y
  have hz : Tendsto (fun n => ∫ t, g n t * evaluate (u n) (gradient k y) t ∂times U)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ => abs_nonneg _)
      (fun n => pair_bound hA (hg' n) (he n) (hi n)) ?_
    simpa using (ht.const_mul A).sqrt
  exact tendsto_nhds_unique (tested_limit h hg hl hw) (hz.comp hσ)

/-- Pairing with any bounded weakly null time sequence gives a vanishing
measurement against each translated kernel. -/
theorem Measured.pair_limit (hm : Measured U u k) (h : VelocityData U u v)
    (ha : Acoustic e p u) (hg : WeakNull U g) (y : Vel) (i : Fin 3) :
    Tendsto (fun n => ∫ x, timeTest U (g n) (u n) i x * reflected k y x)
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro τ hτ
  obtain ⟨ρ,hρ,G,hG⟩ := h.extract hg τ
  have hσ := hτ.comp hρ.tendsto_atTop
  have hd := hm.gradient_limit h ha hg hσ hG
  have hs := annihilates_limit h ha hg hσ hG
  have hz := smoothed_zero hm.kernel (fun j => (hG j).limit) hs hd i
  have he : (∫ x, G i x * reflected k y x) = 0 := congrFun hz y
  refine ⟨ρ, ?_⟩
  have ht := (hG i).test _ (reflected_good hm.kernel y).sq.memLp
  rw [he] at ht
  exact ht

end BoltzmannBlowup.Fluid.LerayAveraging
