module

public import BoltzmannBlowup.Fluid.Classical.Integral

/-!
# Elementary calculus of the differentiated collision products

Section 5 (`eq:control`). The estimates combine the Leibniz bound with
bounds on compact parameter sets. In particular the highest derivative
of a product occurs at most linearly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common upper bound for constants through a fixed finite order. -/
theorem common_bound {m : ℕ} {P : ℕ → ℝ → Prop}
    (h : ∀ i ≤ m, ∃ C, P i C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ m, ∃ C ≤ M, P i C := by
  induction m with
  | zero =>
    obtain ⟨C, hc⟩ := h 0 le_rfl
    exact ⟨max 1 C, le_max_left .., fun i hi => Nat.eq_zero_of_le_zero hi ▸
      ⟨C, le_max_right .., hc⟩⟩
  | succ m ih =>
    obtain ⟨M, hM, hm⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨C, hc⟩ := h (m+1) le_rfl
    refine ⟨max M C, hM.trans (le_max_left ..), fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|hi
    · exact ⟨C, le_max_right .., hc⟩
    obtain ⟨A,hA,ha⟩ := hm i (by omega)
    exact ⟨A,hA.trans (le_max_left ..),ha⟩

/-- Smoothness of the derivatives in the second group of variables. -/
theorem smooth_partial {f : E → F → G} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × F => iteratedFDeriv ℝ n (f p.1) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff.comp hf
  | succ n ih =>
    have h : ContDiff ℝ ∞ (Function.uncurry
        (fun (p : E × F) x => iteratedFDeriv ℝ n (f p.1) x)) :=
      ih.comp (show ContDiff ℝ ∞ (fun p : (E × F) × F => (p.1.1,p.2)) by fun_prop)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => F) G).symm.contDiff.comp
      (h.fderiv (n := ∞) contDiff_snd (by simp))

/-- Uniform bounds on a finite jet over a compact set. -/
theorem compact_partial {f : E → F → G} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {K : Set E} {L : Set F} (hK : IsCompact K) (hL : IsCompact L) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ m, ∀ x ∈ K, ∀ y ∈ L, ‖iteratedFDeriv ℝ i (f x) y‖ ≤ M := by
  have h (i : ℕ) (_ : i ≤ m) :=
    (hK.prod hL).exists_bound_of_continuousOn (smooth_partial hf i).continuous.continuousOn
  obtain ⟨M,hM,hm⟩ := common_bound h
  refine ⟨M,hM,fun i hi x hx y hy => ?_⟩
  obtain ⟨A,hA,ha⟩ := hm i hi
  exact (ha (x,y) ⟨hx,hy⟩).trans hA

/-- A finite jet of a smooth map is bounded on a compact set. -/
theorem compact_jet {f : E → F} (hf : ContDiff ℝ ∞ f)
    {K : Set E} (hK : IsCompact K) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have h (i : ℕ) (_ : i ≤ m) :=
    hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  obtain ⟨M,hM,hm⟩ := common_bound h
  refine ⟨M,hM,fun i hi x hx => ?_⟩
  obtain ⟨A,hA,ha⟩ := hm i hi
  exact (ha x hx).trans hA

/-- Differentiated product estimate with a common bound for each split. -/
theorem product_bound {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) (x : E) {A : ℝ}
    (h : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m-i) g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ 2 ^ m * A := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_
  have he : ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) = 2^m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [← he, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i (by simpa using hi)) (by positivity)

/-- An immediate product estimate if both jets have uniform bounds. -/
theorem product_bound' {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) (x : E) {A B : ℝ} (ha : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ 2 ^ m * (A * B) :=
  product_bound hf hg m x fun i hi =>
    mul_le_mul (ha i hi) (hb _ (Nat.sub_le _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (ha i hi))

/-- A form of the chain estimate allowing a common bound on the inner jet. -/
theorem chain_bound {f : E → F} {g : F → G} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (x : E) {A B : ℝ} (hB : 1 ≤ B)
    (ha : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ A)
    (hb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x‖ ≤ m.factorial * A * B ^ m :=
  norm_iteratedFDeriv_comp_le hg hf (by simp) x ha fun i h hi =>
    (hb i h hi).trans (le_self_pow₀ hB (by omega))

end BoltzmannBlowup.Fluid.Classical
