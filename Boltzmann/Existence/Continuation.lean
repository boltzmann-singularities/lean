module

public import Boltzmann.Existence.Localized

/-!
# Continuation of the finite angular mass solutions

In §4 the undifferentiated a priori bound suffices for continuation.
Starting with the auxiliary solution on the full interval, we extend
the bound in equal time increments. Each increment is allowed to
depend on the regularisation. No compactness of phase space is needed.

Section 4 (`sec:construction`). See `RegularizedBound` and `exists_regularized`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Picard

variable {p M B D : ℝ} {Q : ℕ → Gas → Gas → Gas} {g : Vel → Vel → ℝ}
    {f : Gas} {a : ℝ → ℝ} {μ : Measure ℝ}

private theorem drift_bound (hf : Localized p M Q g f)
    (hd : ∀ t ∈ Icc (0 : ℝ) 2, SliceBound p t D (Q 0 (clip p M f) (clip p M f)))
    (hn : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) (hb : SliceBound p s B f) :
    SliceBound p t (B + D * (t - s)) f := by
  intro x v
  let y := x - t • v
  let b := fun r => f r (y + r • v) v
  have hc : Continuous b :=
    hf.continuous.comp (show Continuous (fun r : ℝ => (r,y + r • v,v)) by fun_prop)
  have hu : b t - b s ≤ D * W p 0 y v * (t - s) := by
    refine derivative_upper_across_one hst hc.continuousOn fun r hr _ => ?_
    have hr' : r ∈ Ioo (0 : ℝ) 2 := ⟨hs.trans_lt hr.1, hr.2.trans_le ht⟩
    have h := (hf.transport r (Ioo_subset_Icc_self hr') y v).hasDerivAt
      (Icc_mem_nhds hr'.1 hr'.2)
    refine ⟨h.differentiableAt, ?_⟩
    have hh := (le_abs_self _).trans (hd r (Ioo_subset_Icc_self hr') (y + r • v) v)
    rw [W_flight] at hh
    exact h.deriv.trans_le hh
  have hl := (le_abs_self _).trans (hb (y + s • v) v)
  rw [W_flight] at hl
  have hb' : f t x v = b t := by simp [b, y]
  have hw : W p t x v = W p 0 y v := by simpa [y] using W_flight p t y v
  rw [abs_of_nonneg (hn t ⟨hs.trans hst,ht⟩ x v), hb', hw]
  calc
    b t ≤ B * W p 0 y v + D * W p 0 y v * (t - s) :=
      (sub_le_iff_le_add'.mp hu).trans (add_le_add_left hl _)
    _ = _ := by ring

/-- The local a priori estimate required for continuation. -/
def RegularizedBound (p B : ℝ) (a : ℝ → ℝ) (μ : Measure ℝ) (g : Vel → Vel → ℝ) : Prop :=
  ∀ T ∈ Ioc (0 : ℝ) 2, ∀ f : Gas, Regularized p a μ g T f →
    ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t B f

private theorem continue_bound (hB : 0 < B) (hf : Localized p (2 * B) Q g f)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v)
    (hn : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v)
    (hb : ∀ x v, |g x v| ≤ B * W p 0 x v) (h : RegularizedBound p B a μ g) :
    ∀ t ∈ Icc (0 : ℝ) 2, SliceBound p t (2 * B) f := by
  obtain ⟨D, hD, hd⟩ := hf.drift
  let δ := B / (D + 1)
  have hδ : 0 < δ := div_pos hB (by positivity)
  have hstep : D * δ ≤ B := by
    have : (D + 1) * δ = B := mul_div_cancel₀ _ (by positivity : D + 1 ≠ 0)
    linarith
  have h₀ : SliceBound p 0 B f := fun x v => by rw [hf.initial]; exact hb x v
  have hwide {s : ℝ} (h' : SliceBound p s B f) : SliceBound p s (2 * B) f :=
    fun x v => (h' x v).trans (mul_le_mul_of_nonneg_right (by linarith) (W_pos _ _ _ _).le)
  have hi : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, t ≤ n * δ → SliceBound p t B f := by
    intro n
    induction n with
    | zero =>
      intro t ht ht'
      rw [le_antisymm (by simpa using ht' : t ≤ 0) ht.1]
      exact h₀
    | succ n ih =>
      intro t ht ht'
      rw [Nat.cast_succ, add_mul, one_mul] at ht'
      rcases ht.1.eq_or_lt with heq | ht₀
      · rw [← heq]
        exact h₀
      refine h t ⟨ht₀, ht.2⟩ f (hf.regularized (by positivity) he hn ht.2 ?_) t
        (right_mem_Icc.mpr ht.1)
      intro r hr
      have hr' := hr.2.trans ht.2
      rcases le_total r (n * δ) with hl | hu
      · exact hwide (ih r ⟨hr.1,hr'⟩ hl)
      have hn₀ : 0 ≤ n * δ := by positivity
      have hprev := ih _ ⟨hn₀,hu.trans hr'⟩ le_rfl
      have hinc : B + D * (r - n * δ) ≤ 2 * B := by
        have : r - n * δ ≤ δ := by linarith [hr.2]
        linarith [mul_le_mul_of_nonneg_left this hD]
      exact fun x v => (drift_bound hf hd hn hn₀ hu hr' hprev x v).trans
        (mul_le_mul_of_nonneg_right hinc (W_pos _ _ _ _).le)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / δ)
  exact fun t ht => hwide (hi n t ht (ht.2.trans ((div_le_iff₀ hδ).mp hn)))

/-- Existence in the weighted space for a fixed regularisation under its
undifferentiated a priori estimate. The bilinear norm need not be uniform
in the kernel or comparable to the reciprocal size of the datum. -/
theorem exists_regularized (hQ : SmoothKernel p Q)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v)
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r)
    (hg : Continuous (fun z : Lines => g z.1 z.2)) (hn : ∀ x v, 0 ≤ g x v)
    (hB : 0 < B) (hb : ∀ x v, |g x v| ≤ B * W p 0 x v)
    (h : RegularizedBound p B a μ g) :
    ∃ f : Gas, Regularized p a μ g 2 f := by
  obtain ⟨f,hf⟩ := exists_localized hQ (show 0 < 2 * B by positivity) hg hb
  have hpos : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v :=
    fun _ ht => hf.nonneg (by positivity) hn ha he ht
  exact ⟨f, hf.regularized (by positivity) he hpos le_rfl (continue_bound hB hf he hpos hb h)⟩

end Boltzmann
