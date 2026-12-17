module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Comparison along noncompact families of characteristics

The continuation step of Proposition 3 (`prop:uniform`) after (4.9)
`eq:bootstrap` needs a uniform gap from the barrier. `uniform_strip_comparison`
proves the gap for an arbitrary index type, without an attained supremum over
space and velocity. Continuity across time one suffices since the derivative
bounds can be integrated separately on the two sides.

Main declarations
* `uniform_strip_comparison`
* `squared_barrier_comparison`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set

variable {a b D L T : ℝ} {f : ℝ → ℝ}

private theorem derivative_upper_on_interval (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ deriv f t ≤ D) :
    f b - f a ≤ D * (b - a) := by
  apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc _ _ a
    (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).1.differentiableWithinAt
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).2

/-- An upper bound on the derivative away from the focus controls every
forward increment across the focus as well. -/
theorem derivative_upper_across_one (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ 1 → DifferentiableAt ℝ f t ∧ deriv f t ≤ D) :
    f b - f a ≤ D * (b - a) := by
  by_cases h : (1 : ℝ) ∈ Ioo a b
  · have h₁ : f 1 - f a ≤ D * (1 - a) :=
      derivative_upper_on_interval h.1.le (hc.mono (Icc_subset_Icc le_rfl h.2.le))
        fun t ht => hd t ⟨ht.1, ht.2.trans h.2⟩ ht.2.ne
    have h₂ : f b - f 1 ≤ D * (b - 1) :=
      derivative_upper_on_interval h.2.le (hc.mono (Icc_subset_Icc h.1.le le_rfl))
        fun t ht => hd t ⟨h.1.trans ht.1, ht.2⟩ ht.1.ne'
    linarith
  exact derivative_upper_on_interval hab hc fun t ht => hd t ht (by rintro rfl; exact h ht)

/-- Last exit from a scalar sublevel set, allowing a single exceptional time. -/
theorem scalar_barrier_across_one (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hi : f a ≤ L)
    (hd : ∀ t ∈ Ioo a b, t ≠ 1 → L < f t →
      DifferentiableAt ℝ f t ∧ deriv f t ≤ 0) :
    f b ≤ L := by
  have hs : IsCompact (Icc a b ∩ f ⁻¹' Iic L) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨c, hc', hmax⟩ := hs.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab, hi⟩
    (continuous_id.continuousOn : ContinuousOn id (Icc a b ∩ f ⁻¹' Iic L))
  have h : f b - f c ≤ 0 * (b - c) := by
    apply derivative_upper_across_one hc'.1.2 (hc.mono (Icc_subset_Icc hc'.1.1 le_rfl))
    intro t ht ht1
    have ht' : t ∈ Ioo a b := ⟨hc'.1.1.trans_lt ht.1, ht.2⟩
    apply hd t ht' ht1
    by_contra! hle
    exact ht.1.not_ge (hmax (a := t) ⟨Ioo_subset_Icc_self ht', hle⟩)
  rw [zero_mul] at h
  exact (sub_nonpos.mp h).trans hc'.2

/-- Control of a comparison family on a slab. At each interior time we
only assume the strip inequality under a simultaneous upper bound for
all indices at that time. The derivative upper bound `D` may depend on
the chosen slab and the regularisation. -/
theorem uniform_strip_comparison {ι : Type*} (b : ι → ℝ → ℝ)
    (hD : 0 ≤ D) (hL : L < 1)
    (hc : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hi : ∀ i, b i 0 ≤ L)
    (hd : ∀ i, ∀ t ∈ Ioo 0 T, t ≠ 1 →
      DifferentiableAt ℝ (b i) t ∧ deriv (b i) t ≤ D)
    (hstrip : ∀ t ∈ Ioo 0 T, t ≠ 1 → (∀ j, b j t ≤ 1) →
      ∀ i, L < b i t → deriv (b i) t ≤ 0) :
    ∀ i, ∀ t ∈ Icc 0 T, b i t ≤ L := by
  let δ := (1 - L) / (D + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hL) (by positivity)
  have hstep : D * δ ≤ 1 - L := by
    have h : (D + 1) * δ = 1 - L := mul_div_cancel₀ _ (by positivity : D + 1 ≠ 0)
    linarith
  have hs : ∀ n : ℕ, ∀ i, ∀ t ∈ Icc 0 T, t ≤ n * δ → b i t ≤ L := by
    intro n
    induction n with
    | zero =>
      intro i t ht ht'
      have he : t = 0 := le_antisymm (by simpa using ht') ht.1
      rw [he]
      exact hi i
    | succ n ih =>
      intro i t ht ht'
      rw [Nat.cast_succ, add_mul, one_mul] at ht'
      apply scalar_barrier_across_one ht.1 (hc i |>.mono (Icc_subset_Icc le_rfl ht.2)) (hi i)
      intro x hx hx1 hxL
      have hx' : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
      refine ⟨(hd i x hx' hx1).1, hstrip x hx' hx1 ?_ i hxL⟩
      intro j
      by_cases hxn : x ≤ n * δ
      · exact (ih j x (Ioo_subset_Icc_self hx') hxn).trans hL.le
      have hn : n * δ ≤ x := (not_le.mp hxn).le
      have hn₀ : 0 ≤ n * δ := by positivity
      have hb := ih j (n * δ) ⟨hn₀, hn.trans hx'.2.le⟩ le_rfl
      have hu : b j x - b j (n * δ) ≤ D * (x - n * δ) :=
        derivative_upper_across_one hn ((hc j).mono (Icc_subset_Icc hn₀ hx'.2.le))
          fun y hy => hd j y ⟨hn₀.trans_lt hy.1, hy.2.trans hx'.2⟩
      have hs' : x - n * δ ≤ δ := by linarith [hx.2]
      linarith [mul_le_mul_of_nonneg_left hs' hD]
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  exact fun i t ht => hs n i t ht (ht.2.trans ((div_le_iff₀ hδ).mp hn))

private theorem derivative_ratio_upper {g w : ℝ → ℝ} {x d e : ℝ}
    (hg : DifferentiableAt ℝ g x) (hw : DifferentiableAt ℝ w x)
    (hg₀ : 0 ≤ g x) (hw₀ : 0 < w x)
    (hd : deriv g x ≤ d * w x) (he : e * w x ≤ deriv w x) :
    deriv (g / w) x ≤ d - g x / w x * e := by
  rw [(hg.hasDerivAt.div hw.hasDerivAt hw₀.ne').deriv, div_le_iff₀ (by positivity)]
  calc
    _ ≤ d * w x * w x - g x * (e * w x) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hd hw₀.le) (mul_le_mul_of_nonneg_left he hg₀)
    _ = _ := by field_simp

/-- Consequence of the differential inequality for the normalised
squared lengths, with the strip width independent of the characteristic.
The number `A` may depend on the regularisation. -/
theorem normalised_bootstrap {ι : Type*} {ε A : ℝ} (b : ι → ℝ → ℝ)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hε : 0 < ε)
    (hc : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hi : ∀ i, b i 0 ≤ 1 / 4)
    (hd : ∀ i, ∀ t ∈ Ioo 0 T, t ≠ 1 →
      DifferentiableAt ℝ (b i) t ∧ deriv (b i) t ≤ D)
    (hstrip : ∀ t ∈ Ioo 0 T, t ≠ 1 → (∀ j, b j t ≤ 1) →
      ∀ i, 3 / 4 ≤ b i t → deriv (b i) t ≤ A * (1 - b i t) - ε) :
    ∃ L < (1 : ℝ), ∀ i, ∀ t ∈ Icc 0 T, b i t ≤ L := by
  let δ := min (1 / 4 : ℝ) (ε / (A + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 / 4 := min_le_left _ _
  have hAδ : A * δ ≤ ε := by
    have h : (A + 1) * δ ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    linarith
  refine ⟨1 - δ, by linarith, uniform_strip_comparison b hD (by linarith) hc
    (fun i => by linarith [hi i]) hd ?_⟩
  intro t ht ht1 h i hi'
  have hs := hstrip t ht ht1 h i (by linarith)
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - b i t ≤ δ) hA]

/-- From `eq:bootstrap` for unnormalised squared lengths `g` and a logarithmic
derivative bound for squared barriers `w`, deduce a uniform comparison
on the whole slab. The bound `D` is the fixed-regularisation upper bound,
used only to extend comparison in time. -/
theorem squared_barrier_comparison {ι : Type*} {ε A C : ℝ}
    (g w E : ι → ℝ → ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 < ε)
    (hg : ∀ i, ContinuousOn (g i) (Icc 0 T))
    (hw : ∀ i, ContinuousOn (w i) (Icc 0 T))
    (hg₀ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ g i t)
    (hw₀ : ∀ i, ∀ t ∈ Icc 0 T, 0 < w i t)
    (hi : ∀ i, g i 0 / w i 0 ≤ 1 / 4)
    (hd : ∀ i, ∀ t ∈ Ioo 0 T, t ≠ 1 →
      DifferentiableAt ℝ (g i) t ∧ DifferentiableAt ℝ (w i) t ∧
      deriv (g i) t ≤ D * w i t ∧ 1 ≤ E i t ∧
      2 * (C + 1) * ε * E i t * w i t ≤ deriv (w i) t)
    (hboot : ∀ t ∈ Ioo 0 T, t ≠ 1 → (∀ j, g j t ≤ w j t) →
      ∀ i, deriv (g i) t ≤ C * ε * E i t * w i t + A * (1 - g i t / w i t) * w i t) :
    ∃ L < (1 : ℝ), ∀ i, ∀ t ∈ Icc 0 T, g i t ≤ L * w i t := by
  let b := fun i => g i / w i
  have hc : ∀ i, ContinuousOn (b i) (Icc 0 T) :=
    fun i => (hg i).div (hw i) fun t ht => (hw₀ i t ht).ne'
  have hdb : ∀ i, ∀ t ∈ Ioo 0 T, t ≠ 1 →
      DifferentiableAt ℝ (b i) t ∧ deriv (b i) t ≤ D := by
    intro i t ht ht1
    have h := Ioo_subset_Icc_self ht
    obtain ⟨hgd, hwd, hg', hE, hw'⟩ := hd i t ht ht1
    have h₀ := hw₀ i t h
    refine ⟨hgd.div hwd h₀.ne', ?_⟩
    have he : 0 * w i t ≤ deriv (w i) t := by
      have : 0 < E i t := zero_lt_one.trans_le hE
      rw [zero_mul]
      exact le_trans (by positivity) hw'
    simpa [b] using derivative_ratio_upper hgd hwd (hg₀ i t h) h₀ hg' he
  have hs : ∀ t ∈ Ioo 0 T, t ≠ 1 → (∀ j, b j t ≤ 1) →
      ∀ i, 3 / 4 ≤ b i t → deriv (b i) t ≤ A * (1 - b i t) - ε := by
    intro t ht ht1 hall i hi'
    have h := Ioo_subset_Icc_self ht
    obtain ⟨hgd, hwd, _, hE, hw'⟩ := hd i t ht ht1
    have hle : ∀ j, g j t ≤ w j t :=
      fun j => (div_le_one (hw₀ j t h)).mp (hall j)
    have h₁ := hboot t ht ht1 hle i
    rw [← add_mul] at h₁
    have h₂ := derivative_ratio_upper hgd hwd (hg₀ i t h) (hw₀ i t h) h₁ hw'
    apply h₂.trans
    change C * ε * E i t + A * (1 - b i t) - b i t * (2 * (C + 1) * ε * E i t) ≤ _
    have h₃ : 0 < E i t := zero_lt_one.trans_le hE
    have h₄ : ε ≤ ε * E i t := le_mul_of_one_le_right hε.le hE
    have h₅ := mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 2 * (C + 1) * ε * E i t)
    linarith [show 0 ≤ C * ε * E i t by positivity]
  obtain ⟨L, hL, hbound⟩ := normalised_bootstrap b hD hA hε hc hi hdb hs
  exact ⟨L, hL, fun i t ht => (div_le_iff₀ (hw₀ i t ht)).mp (hbound i t ht)⟩

/-- In the angular cutoff case the quadratic continuation inequality
keeps the order zero norm on its small branch. -/
theorem cutoff_quadratic_bootstrap {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hsmall : 8 * C ^ 2 * ε ≤ 1) (d : ℝ → ℝ)
    (hc : ContinuousOn d (Icc 0 T)) (hi : d 0 ≤ C * ε)
    (hb : ∀ t ∈ Icc 0 T, d t ≤ C * ε + C * d t ^ 2) :
    ∀ t ∈ Icc 0 T, d t < 2 * C * ε := by
  intro t ht
  by_contra! h
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) (show 2 * C * ε ∈ Icc (d 0) (d t) from
      ⟨by nlinarith, h⟩)
  have hs := hb x (Icc_subset_Icc le_rfl ht.2 hx)
  rw [he] at hs
  have h' := mul_le_mul_of_nonneg_right hsmall (mul_pos hC hε).le
  linarith [mul_pos hC hε]

/-- Absorption for every higher order with the same smallness condition,
independent of the constants in the lower order terms. -/
theorem cutoff_higher_bootstrap {C ε A d₀ dN : ℝ} (hC : 0 ≤ C)
    (hsmall : 8 * C ^ 2 * ε ≤ 1) (hd₀ : d₀ ≤ 2 * C * ε)
    (hdN : 0 ≤ dN) (hb : dN ≤ A * ε + C * d₀ * dN) :
    dN ≤ 2 * A * ε := by
  have h : C * d₀ ≤ 1 / 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h hdN]

/-- Cutoff uniqueness from its scalar comparison inequality in §6.
There is no dependence on a competing solution's a priori bound. -/
theorem cutoff_uniqueness_comparison {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hsmall : 4 * C * ε ≤ 1) (d : ℝ → ℝ)
    (hc : ContinuousOn d (Icc 0 T)) (hi : d 0 = 0)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (hb : ∀ t ∈ Icc 0 T, d t ≤ C * (ε + d t) * d t) :
    ∀ t ∈ Icc 0 T, d t = 0 := by
  have hl : ∀ x ∈ Icc 0 T, 0 < d x → ε < d x := by
    intro x hx h
    have h' := (le_mul_iff_one_le_left h).mp (hb x hx)
    by_contra! he
    nlinarith
  intro t ht
  by_contra h
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) (show ε ∈ Icc (d 0) (d t) from
      ⟨hi.trans_le hε.le, (hl t ht (lt_of_le_of_ne (hn t ht) (Ne.symm h))).le⟩)
  exact (hl x (Icc_subset_Icc le_rfl ht.2 hx) (he.symm ▸ hε)).ne he.symm

end Boltzmann
