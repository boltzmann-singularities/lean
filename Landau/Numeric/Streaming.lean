module

public import Landau.Numeric.StreamingBarrier

/-!
# A numerical constant for the streaming bound

The paragraph after Theorem 1 estimates v · ∇ₓ f uniformly for t < 1.
Applying the comparison in `Streaming.halve` repeatedly removes all
dependence on the values of higher-order constants in (3.1)–(3.2).
The result applies to the family constructed in `Numeric.controlled`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace Landau.Numeric

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- All six ordinary coordinate derivatives obey one numerical bound.
The preliminary constant only supplies the starting point of the iteration. -/
theorem first_le_root (hg : Controlled ε C g) (hn : Estimates ε g)
    (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹) (I : Word 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g t) q| ≤ 10 ^ 16 * √(P q.1 q.2) := by
  let R := fun n : ℕ => (10 : ℝ) ^ 16 + mixedConst C 1 * (1 / 2 : ℝ) ^ n
  have hc := mixedConst_pos hg 1
  have hR (n : ℕ) : 10 ^ 16 ≤ R n := le_add_of_nonneg_right (by positivity)
  have h (n : ℕ) : ∀ t ∈ Ico (0 : ℝ) 1, ∀ p : Phase,
      |mixed I 1 (g t) p| ≤ R n * √(P p.1 p.2) := by
    induction n with
    | zero =>
      intro u hu p
      refine (hg.mixed_bound I (Bernstein.wCount_le I) hu p).trans ?_
      have h₀ : mixedConst C 1 ≤ R 0 := by
        unfold R
        rw [pow_zero, mul_one]
        exact le_add_of_nonneg_left (by positivity)
      exact mul_le_mul h₀ (Streaming.profile_derivative_le_root p)
        (mul_nonneg (P_pos _ _).le (D_pos (bracket_pos _)).le) (hc.le.trans h₀)
    | succ n ih =>
      intro u hu p
      refine (Streaming.halve hg hn he (hR n) I ih hu p).trans ?_
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      unfold R
      rw [pow_succ (1 / 2 : ℝ) n]
      linarith
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hl' : Tendsto R atTop (𝓝 (10 ^ 16)) := by
    simpa only [mul_zero, add_zero] using
      ((hl.const_mul (mixedConst C 1)).const_add ((10 : ℝ) ^ 16))
  exact ge_of_tendsto (hl'.mul_const (√(P q.1 q.2))) (Eventually.of_forall fun n => h n t ht q)

/-- Numerical pointwise streaming estimate in the original variables. -/
theorem streaming_le (hg : Controlled ε C g) (hn : Estimates ε g)
    (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹) (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    |streaming (physical ε g) t x v| ≤ 10 ^ 17 * ε := by
  let q := shearCLM (1 - t) (x,v)
  have hF : ‖fderiv ℝ (g t) q‖ ≤ 6 * (10 ^ 16 * √(P q.1 q.2)) := by
    simpa only [norm_iteratedFDeriv_one, pow_one] using
      norm_iteratedFDeriv_le_of_mixed (fun I : Word 1 => first_le_root hg hn he I ht q)
  have hp : √(P q.1 q.2) * ‖v‖ ≤ 1 := by
    have hv : ‖v‖ ≤ D (bracket q.2) :=
      (norm_le_bracket v).trans (le_D (bracket_pos v).le)
    exact (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)).trans (root_mul_D_le_one _ _)
  have hc := ((fderiv ℝ (g t) q).le_opNorm (v,0)).trans
    (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)] at hc
  have h : ‖fderiv ℝ (g t) q (v,0)‖ ≤ 10 ^ 17 := by linarith only [hc,hp]
  have hd : HasFDerivAt (fun y : Vel => (y, v)) (ContinuousLinearMap.inl ℝ Vel Vel) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have hs := ((hg.smooth_physical ht).differentiable (by simp) (x, v)).hasFDerivAt
  change |fderiv ℝ ((fun q : Phase => physical ε g t q.1 q.2) ∘ (fun y => (y, v))) x v| ≤ _
  rw [(hs.comp x hd).fderiv, hg.fderiv_physical ht]
  have hv : shearCLM (1 - t) (ContinuousLinearMap.inl ℝ Vel Vel v) = (v,0) := by simp
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hv, smul_eq_mul,
    abs_mul, abs_of_pos hg.pos, ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h hg.pos.le).trans_eq (mul_comm _ _)

/-- Uniform numerical supremum bound for the first term following Theorem 1. -/
theorem streaming_sup (hg : Controlled ε C g) (hn : Estimates ε g)
    (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹) (ht : t ∈ Ico (0 : ℝ) 1) :
    phaseSup (streaming (physical ε g) t) ≤ 10 ^ 17 * ε :=
  phaseSup_le (streaming_le hg hn he ht)

/-- The additional conclusions of Theorem 1 with a numerical streaming constant. -/
theorem further {B c : ℝ} (hg : Controlled ε C g) (hn : Estimates ε g)
    (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹)
    (hs : FocusingSolution ε B (physical ε g) (focusTrace ε g) c) :
    FurtherConclusions ε (10 ^ 17) (dissipationConst C) (physical ε g) (focusTrace ε g) := by
  have h := hg.further hs
  exact ⟨h.entropy, h.fields, ⟨h.sharp.pos, h.sharp.bounded, fun _ ht => streaming_sup hg hn he ht,
    h.sharp.rates⟩, h.blowup, h.no_extension, h.cusp⟩

end Landau.Numeric
