module

public import BoltzmannBlowup.Fluid.Pulse.Scale
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Calculus for the derivatives in the shell estimates

The derivative bounds in `eq:data` use linear restrictions of a larger
family of changes of variables. We record the estimates for composition,
products and compact sets, keeping all constants independent of scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear pullback bound for derivatives at a point. -/
theorem jet_linear {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => f (L q)) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖^j := by
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (L x)).norm_compContinuousLinearMap_le (fun _ : Fin j => L)

/-- Affine pullback with base point p. -/
theorem jet_affine {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (p : F) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => f (p + L q)) 0‖ ≤ ‖iteratedFDeriv ℝ j f p‖ * ‖L‖^j := by
  have hs : ContDiff ℝ ∞ (fun z => f (p+z)) := hf.comp (contDiff_const.add contDiff_id)
  simpa only [map_zero, iteratedFDeriv_comp_add_left, add_zero] using jet_linear hs L 0 j

/-- Contractions give estimates uniform in the derivative order. -/
theorem jet_restrict {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => f (L q)) 0‖ ≤ ‖iteratedFDeriv ℝ j f 0‖ := by
  have h := jet_linear hf L 0 j
  rw [map_zero] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))

/-- Constants factor out of a derivative at every order, including zero. -/
theorem jet_mul_const {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : 0 ≤ c)
    (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => c * f q) x‖ = c * ‖iteratedFDeriv ℝ j f x‖ := by
  change ‖iteratedFDeriv ℝ j (c • f) x‖ = _
  rw [iteratedFDeriv_const_smul_apply ((hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt)]
  exact norm_smul_of_nonneg hc (iteratedFDeriv ℝ j f x)

/-- Adding a positive constant costs at most its value at order zero. -/
theorem jet_add_const {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : 0 ≤ c)
    (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => c + f q) x‖ ≤ c + ‖iteratedFDeriv ℝ j f x‖ := by
  change ‖iteratedFDeriv ℝ j ((fun _ => c) + f) x‖ ≤ _
  rw [iteratedFDeriv_add contDiff_const (hf.of_le (by simp)), Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  by_cases hj : j = 0
  · rw [hj, norm_iteratedFDeriv_zero, Real.norm_of_nonneg hc]
  · simpa only [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero] using hc

/-- Leibniz bound with uniform bounds through the specified order. -/
theorem jet_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B : ℝ} {x : E} {m : ℕ}
    (ha : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun q => f q * g q) x‖ ≤ (2:ℝ)^m * A * B := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := m) (by simp)).trans ?_
  have hp : 0 ≤ A := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have he : (2:ℝ)^m = ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose m).symm
  rw [he, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (by positivity)) (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

/-- Vanishing in a neighbourhood implies exact vanishing of all derivatives. -/
theorem jet_zero {f : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] 0) (j : ℕ) :
    iteratedFDeriv ℝ j f x = 0 := by
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases hj : j = 0
  · apply norm_eq_zero.mp
    rw [hj, norm_iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  · change iteratedFDeriv ℝ j (fun _ : E => (0:ℝ)) x = 0
    rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply]

/-- One common bound for the derivatives up to order m on a compact ball. -/
theorem jet_ball [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (r : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ x, ‖x‖ ≤ r → ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have h (j : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) r).bddAbove_image
      (hf.continuous_iteratedFDeriv (m := j) (by simp)).norm.continuousOn
    refine ⟨C, fun x hx => hC (mem_image_of_mem _ ?_)⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  choose C hc using h
  obtain ⟨B, hB⟩ := ((finite_Iic m).image C).bddAbove
  exact ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx j hj =>
    (hc j x hx).trans ((hB (mem_image_of_mem C hj)).trans (le_max_left _ _))⟩

end BoltzmannBlowup.Fluid.Pulse
